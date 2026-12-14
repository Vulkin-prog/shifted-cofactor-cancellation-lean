#!/usr/bin/env python3
"""Replay the two original programs from the exact, digest-checked Zenodo archive."""
import hashlib, json, subprocess, sys, tempfile, zipfile
from pathlib import Path

def digest(b):
    return hashlib.sha256(b).hexdigest()

root = Path(__file__).resolve().parents[1]
source = json.loads((root/'docs/source.json').read_text())
edition = next(f for f in source['files'] if f['filename'].endswith('.zip'))
path = Path(sys.argv[1])
archive_bytes = path.read_bytes()
if digest(archive_bytes)!=edition['sha256']:
    raise SystemExit('Unexpected archive digest')
results = {}
with zipfile.ZipFile(path) as archive, tempfile.TemporaryDirectory() as directory:
    for name,reference in [('finite_checks','finite_checks_results'),('observation_checks','observation_results')]:
        prefix = 'Shifted_Cofactor_Cancellation_sources/checks/'
        program = archive.read(prefix+name+'.py')
        expected = archive.read(prefix+reference+'.json')
        executable = Path(directory)/(name+'.py')
        executable.write_bytes(program)
        result = Path(directory)/(reference+'.json')
        result_run = subprocess.run([sys.executable,str(executable),'--output',str(result)],
                                    cwd=directory,check=True,capture_output=True)
        original = json.loads(expected)
        current = json.loads(result.read_bytes())
        original_env = original.pop('environment',None)
        current_env = current.pop('environment',None)
        if current!=original:
            raise SystemExit('Result mismatch for '+name)
        results[name] = dict(source_sha256=digest(program),reference_sha256=digest(expected),
             output_sha256=digest(result.read_bytes()),original_environment=original_env,
             environment=current_env,all_results_equal_excluding_environment=True,
             identical_bytes=result.read_bytes()==expected)
print(json.dumps(results,indent=2))
