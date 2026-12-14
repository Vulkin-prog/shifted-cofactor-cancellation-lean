#!/usr/bin/env python3
"""Rebuild the OpenAI family 007 dependency closure. Run with lake env python3."""
import argparse
import concurrent.futures
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[1]
PIN = '0a7d702ba75db81ba09de7600adeefcd637588c1'
MATHLIB = '0c200c9b54fe785fbaeea52be8f47c60245788bc'
MAIN = 'OAI.NumberTheory.TwoPointCorrelations.FinalMain'
OPTIONS = ['-s','65536','-j','1']
SPARSE = ['/LICENSE','/lean/OAI/NumberTheory/TwoPoint/','/lean/OAI/NumberTheory/TwoPointCorrelations/',
          '/lean/OAI/NumberTheory/Jacobsthal/','/lean/OAI/NumberTheory/EgyptianFractions/',
          '/lean/patches/PrimeNumberTheoremAnd-lean4341.patch','/lean/patches/StrongPNT-lean4341.patch']

def capture(*args,cwd=None):
    return subprocess.check_output(args,text=True,cwd=cwd).strip()

def verify(cond,message):
    if not cond:
        raise RuntimeError(message)

def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()

def path(m):
    verify(re.fullmatch(r'[\w.]+',m) and '..' not in m,'Unexpected module name')
    return Path(m.replace('.','/')+'.lean')

def checkout(target):
    if not target.exists():
        target.mkdir(parents=True)
        def git(*args):
            subprocess.run(['git',*args],cwd=target,check=True)
        git('init','--quiet')
        git('remote','add','origin','https://github.com/openai/math.git')
        git('config','remote.origin.promisor','true')
        git('config','remote.origin.partialclonefilter','tree:0')
        git('sparse-checkout','set','--no-cone',*SPARSE)
        git('fetch','--depth=1','--filter=tree:0','origin',PIN)
        git('checkout','--quiet','--detach',PIN)

def imports(src):
    return list(dict.fromkeys(re.findall(r'^(?:public )?import +([\w.]+)',src,re.M)))

def base_module(src):
    deps = imports(src)
    src = re.sub(r'^import +[\w.]+[^\n]*\n','',src,flags=re.M).strip()
    lines = ['module','','/- Adapted to Lean 4.37.0-rc2 from the OpenAI math release 0a7d702b.',
             '   See the accompanying provenance record for upstream sources and authors. -/']
    lines += ['public import '+dep for dep in deps]
    lines += ['','set_option autoImplicit false','set_option maxHeartbeats 800000','@[expose] public section','']
    lines += [line.rstrip() for line in src.splitlines()]
    return '\n'.join(lines)+'\n'

def extra_sources(src):
    # These are complete new-file hunks, supplied in the pinned upstream patches.
    # Only the selected Erdos970 paths are read. No setup actions from upstream are run.
    result = {}
    for lib in ('PrimeNumberTheoremAnd','StrongPNT'):
        patch = (src/'lean/patches'/(lib+'-lean4341.patch')).read_text()
        for block in patch.split('diff --git ')[1:]:
            name = block.splitlines()[0].split(' ')[0][2:]
            if not name.startswith(lib+'/Erdos970/'):
                continue
            lines=block.splitlines()
            start=next(i for i,s in enumerate(lines) if s.startswith('@@ '))
            verify('--- /dev/null' in lines and all(s.startswith('+') for s in lines[start+1:]),
                   'Unexpected patch format in '+name)
            result[name]='\n'.join(line[1:] for line in lines[start+1:])+'\n'
    return result

def prepare(src,out,db):
    verify(capture('git','rev-parse','HEAD',cwd=src)==PIN,'Wrong source revision')
    extra=extra_sources(src)
    graph={}
    for m,row in db.items():
        rel=path(m)
        raw=(src/'lean'/rel).read_text() if m.startswith('OAI.') else extra[str(rel)]
        verify(digest(raw)==row['input'],'Input hash mismatch for '+m)
        lines=base_module(raw).splitlines(True)
        for start,stop,new in reversed(row.get('edits',[])):
            lines[start:stop]=new
        code=''.join(lines)
        verify(digest(code)==row['output'],'Adaptation hash mismatch for '+m)
        dest=out/rel
        dest.parent.mkdir(parents=True,exist_ok=True)
        if not dest.exists() or dest.read_text()!=code:
            dest.write_text(code)
        deps=imports(code)
        for dep in deps:
            verify(dep in db or dep.startswith(('Mathlib','Batteries','Lean.','Std.','Aesop')),
                   'Untracked dependency '+dep)
        graph[m]={dep for dep in deps if dep in db}
    return graph

def build(work,graph,jobs):
    out = work/'build'
    logs = work/'logs'
    for directory in [out,logs]:
        directory.mkdir(exist_ok=True)
    os.environ['LEAN_PATH']=str(out)+os.pathsep+os.environ.get('LEAN_PATH','')
    os.environ['LEAN_NUM_THREADS']='1'
    def compile_module(m):
        rel=path(m)
        target=out/rel.with_suffix('.olean')
        target.parent.mkdir(exist_ok=True,parents=True)
        log=logs/(m+'.log')
        with log.open('w') as f:
            proc=subprocess.run(['lean',*OPTIONS,'-o',str(target),str(rel)],cwd=work/'lean',
                stdin=subprocess.DEVNULL,stdout=f,stderr=subprocess.STDOUT)
        verify(proc.returncode==0,'Compilation failed in '+m+', see '+str(log))
    pending=set(graph)
    done=set()
    active={}
    # No compiled artifact is trusted from a previous build.
    with concurrent.futures.ThreadPoolExecutor(jobs) as pool:
        while pending or active:
            for m in sorted(m for m in pending if graph[m]<=done):
                if len(active)==jobs:
                    break
                pending.remove(m)
                active[pool.submit(compile_module,m)]=m
            verify(active,'Import cycle')
            for f in concurrent.futures.wait(active,return_when=concurrent.futures.FIRST_COMPLETED)[0]:
                m=active.pop(f)
                f.result()
                done.add(m)
                if len(done)%25==0 or len(done)==len(graph):
                    print(len(done),'of',len(graph),'compiled',flush=True)
    (work/'Check.lean').write_bytes((HERE/'Check.lean.in').read_bytes())
    report=capture('lean','--trust=0','-j','1','Check.lean',cwd=work)
    print(report)
    verify(report.count('depends on axioms: [propext, Classical.choice, Quot.sound]')==3,
           'Unexpected axiom report')
    (work/'axioms.txt').write_text(report+'\n')

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checkout',type=Path,help='Use an existing checkout of openai/math at the pinned SHA')
    parser.add_argument('--jobs',type=int,default=2)
    parser.add_argument('--prepare-only',action='store_true')
    parser.add_argument('--fresh',action='store_true',help='Replay the entire environment in a fresh kernel')
    args=parser.parse_args()
    work=PROJECT/'.lake'/'two-point'
    work.mkdir(parents=True,exist_ok=True)
    src=args.checkout.resolve() if args.checkout else work/'upstream'
    if not args.checkout:
        checkout(src)
    db=json.loads((HERE/'port.json').read_text())
    graph=prepare(src,work/'lean',db)
    print('Verified',len(graph),'upstream and adapted file pairs',flush=True)
    if args.prepare_only:
        return
    verify('version 4.37.0-rc2' in capture('lean','--version'),'Wrong Lean toolchain')
    verify(capture('git','rev-parse','HEAD',cwd=PROJECT/'.lake/packages/mathlib')==MATHLIB,
           'Wrong Mathlib revision')
    build(work,graph,args.jobs)
    if args.fresh:
        subprocess.run(['leanchecker','--fresh','--verbose',MAIN],check=True,cwd=work)

if __name__ == '__main__':
    main()
