#!/usr/bin/env python3
"""Compile the five local proof modules and check the axiom reports.
Requires the normal library build and a completed build.py run.
"""
from build import HERE, PROJECT, OPTIONS, MATHLIB, PIN, capture, digest, path, verify
import argparse
import json
import os
import subprocess

MODULES=['Dilation','Residue','LogTransfer','DilationLaw','SignGram']
RESULTS=['liouville_unpretentious','mu_unpretentious','ordinary','log_affine','shifted_sign',
         'pair_zero','uniform_sign_bank']
UPSTREAM=['liouville_log_saving','binary_corrected_elliott','affine_corrected_elliott']

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--fresh',action='store_true')
    args=parser.parse_args()
    work=PROJECT/'.lake/two-point'
    out=work/'build'
    verify(out.is_dir(),'Run build.py first')
    verify('version 4.37.0-rc2' in capture('lean','--version'),'Wrong toolchain')
    verify(capture('git','rev-parse','HEAD',cwd=PROJECT/'.lake/packages/mathlib')==MATHLIB,
           'Wrong Mathlib revision')
    os.environ['LEAN_PATH']=str(out)+os.pathsep+os.environ.get('LEAN_PATH','')
    db=json.loads((HERE/'port.json').read_text())
    for name,row in db.items():
        verify(digest((work/'lean'/path(name)).read_text())==row['output'],'Mismatch in '+name)
    sources={}
    for name in MODULES:
        code=(HERE/(name+'.lean.in')).read_text()
        sources[name]=digest(code)
        (work/(name+'.lean')).write_text(code)
        subprocess.run(['lean','--trust=0',*OPTIONS,'-o',str(out/(name+'.olean')),name+'.lean'],
                       cwd=work,check=True)
        print('Checked',name,flush=True)
    names=(['OAI.OrdinaryTwoPointCorrelations.'+n for n in UPSTREAM]+
           ['ShiftedCofactor.TwoPoint.'+n for n in RESULTS])
    checks='import SignGram\n'+''.join('#print axioms '+n+'\n' for n in names)
    (work/'Results.lean').write_text(checks)
    report=capture('lean','--trust=0',*OPTIONS,'Results.lean',cwd=work)
    verdicts={}
    for n in names:
        prefix="'"+n+"' depends on axioms: "
        line=next((s for s in report.splitlines() if s.startswith(prefix)),None)
        verify(line and line[len(prefix):]=='[propext, Classical.choice, Quot.sound]',
               'Unexpected report: '+str(line))
        verdicts[n]=line[len(prefix)+1:-1].split(', ')
    print(report,flush=True)
    if args.fresh:
        subprocess.run(['leanchecker','--fresh','--verbose','SignGram'],check=True,cwd=work)
    stats=dict(lean='v4.37.0-rc2',mathlib=MATHLIB,source='https://github.com/openai/math/tree/'+PIN,
               manifest_sha256=digest((HERE/'port.json').read_text()),
               upstream_modules=len(db),modules_with_specific_edits=sum('edits' in r for r in db.values()),
               namespace_counts={k:sum(m.startswith(k+'.') for m in db)
                                 for k in ['OAI','PrimeNumberTheoremAnd','StrongPNT']},
               source_sha256=sources,axiom_inventory=verdicts,
               fresh_kernel_replay='leanchecker --fresh --verbose SignGram' if args.fresh else None,
               status='accepted',scope='Local Lean checks of the optional component. No Palomar submission.')
    (work/'bridge.json').write_text(json.dumps(stats,indent=2)+'\n')
    print('Report in .lake/two-point/bridge.json')

if __name__ == '__main__':
    main()
