"""Focused direct Lean checks; use only when shared compiler checking resumes.

Uses the owner's shared launcher, never another full Lake build or an
unthrottled compiler. All new oleans are isolated outside the project cache.
"""
from pathlib import Path
import argparse
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile

repo = Path(__file__).resolve().parent.parent
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--launcher', type=Path,
                    default=Path('/private/tmp/drr-whole-sweep-20261011/toolchain/bin/lean'))
parser.add_argument('--reuse-receipt', type=Path,
                    help='Reuse only a source- and artifact-hashed successful prefix.')
args = parser.parse_args()
if not args.launcher.is_file():
    sys.exit('Shared launcher unavailable; ask the build owner for its current path.')

prefix = 'RequestProject.Parshin.IndependentRegulator'
modules = [prefix + '.' + n for n in [
    'LocalLedger', 'PicardCalibration', 'QuarticCalibration', 'CianiCharacters',
    'TensorProjection', 'PicardSupport', 'PicardHeightNorm']]
modules += [prefix, prefix + '.Audit']
paths = [repo / (m.replace('.', '/') + '.lean') for m in modules]

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def proof_source(text):
    # Nested Lean block comments, line comments and string literals are data.
    out = []
    i = depth = 0
    while i < len(text):
        if text[i:i+2] == '/-':
            depth += 1
            i += 2
        elif depth and text[i:i+2] == '-/':
            depth -= 1
            i += 2
        elif depth:
            out.append('\n' if text[i] == '\n' else ' ')
            i += 1
        elif text[i:i+2] == '--':
            end = text.find('\n', i)
            i = len(text) if end < 0 else end
        elif text[i] == '"':
            i += 1
            while i < len(text) and text[i] != '"':
                i += 2 if text[i] == '\\' else 1
            i += 1
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)

for p in paths:
    if re.search(r'\b(?:sorry|admit|sorryAx|native_decide|unsafe|implemented_by)\b'
                 r'|^\s*axiom\s', proof_source(p.read_text()), re.M):
        sys.exit('Forbidden proof escape: ' + str(p))

sources = {str(p.relative_to(repo)): digest(p) for p in paths}
launcher_hash = digest(args.launcher)
previous = json.loads(args.reuse_receipt.read_text()) if args.reuse_receipt else None
out = (Path(previous['output_directory']) if previous else
       Path(tempfile.mkdtemp(prefix='independent-regulator-check-')))
env = os.environ.copy()
lake = Path('/Users/pencilbard/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lake')
leanpath = subprocess.check_output([str(lake), 'env', 'printenv', 'LEAN_PATH'],
                                   cwd=repo, text=True).strip()
env.update(LEAN_PATH=str(out / 'lib') + ':' + leanpath, LEAN_NUM_THREADS='1')
import_roots = [Path(p) for p in env['LEAN_PATH'].split(':')]
source_roots = [repo] + list((repo / '.lake/packages').iterdir()) + [lake.parent.parent / 'src/lean']
config_hashes = {n: digest(repo / n) for n in ['lean-toolchain', 'lakefile.toml', 'lake-manifest.json']}

def import_fingerprints(source):
    result = {}
    for name in re.findall(r'^import\s+(\S+)', proof_source(source.read_text()), re.M):
        rel = Path(name.replace('.', '/'))
        artifact = next((p / rel.with_suffix('.olean') for p in import_roots
                         if (p / rel.with_suffix('.olean')).is_file()), None)
        if artifact is None:
            raise RuntimeError('Missing import artifact: ' + name)
        parts = [p for p in [artifact, Path(str(artifact) + '.private'),
                            Path(str(artifact) + '.server')] if p.is_file()]
        data = {'artifacts': {str(p): digest(p) for p in parts}}
        src = next((p / rel.with_suffix('.lean') for p in source_roots
                    if (p / rel.with_suffix('.lean')).is_file()), None)
        if src:
            data['source'] = {'path': str(src), 'sha256': digest(src)}
        result[name] = data
    return result

report = {'status': 'RUNNING', 'started_utc': datetime.datetime.now(
    datetime.timezone.utc).isoformat(), 'sources': sources,
    'launcher': str(args.launcher), 'launcher_sha256': launcher_hash,
    'output_directory': str(out), 'config_hashes': config_hashes, 'checks': []}
if previous:
    report['reused_from_started_utc'] = previous['started_utc']
destination = repo / 'docs/Parshin/INDEPENDENT_REGULATOR_2026-10-12.verification.json'

def save():
    destination.write_text(json.dumps(report, indent=2) + '\n')

save()
reuse_prefix = (previous is not None and previous['launcher_sha256'] == launcher_hash
                and previous.get('config_hashes') == config_hashes)
old_checks = {c['module']: c for c in previous['checks']} if previous else {}
for module, source in zip(modules, paths):
    target = out / 'lib' / (module.replace('.', '/') + '.olean')
    target.parent.mkdir(parents=True, exist_ok=True)
    log = out / (module.split('.')[-1] + '.log')
    command = [str(args.launcher), '-o', str(target), str(source)]
    imports = import_fingerprints(source)
    old = old_checks.get(module, {})
    reuse_prefix = (reuse_prefix and old.get('exit_code') == 0 and target.is_file()
                    and previous['sources'].get(str(source.relative_to(repo))) == digest(source)
                    and old.get('artifact_sha256') == digest(target)
                    and old.get('direct_import_fingerprints') == imports)
    if reuse_prefix:
        reused = dict(old, reused=True)
        report['checks'].append(reused)
        print('REUSE ' + module, flush=True)
        save()
        continue
    print('CHECK ' + module, flush=True)
    with log.open('w') as stream:
        result = subprocess.run(command, cwd=repo, env=env,
                                stdout=stream, stderr=subprocess.STDOUT)
    report['checks'].append({'module': module, 'exit_code': result.returncode,
                            'command': command, 'log': str(log),
                            'direct_import_fingerprints': imports})
    if result.returncode == 0:
        report['checks'][-1]['artifact_sha256'] = digest(target)
    save()
    print(log.read_text(), flush=True)
    if imports != import_fingerprints(source):
        report['status'] = 'IMPORT_CHANGED_DURING_CHECK'
        save()
        sys.exit(1)
    if result.returncode:
        report['status'] = 'FAILED'
        save()
        sys.exit(result.returncode)

audit = (out / 'Audit.log').read_text()
unchanged = (sources == {str(p.relative_to(repo)): digest(p) for p in paths}
             and config_hashes == {n: digest(repo / n) for n in config_hashes})
if not unchanged or launcher_hash != digest(args.launcher):
    report['status'] = 'SOURCE_OR_LAUNCHER_CHANGED'
elif 'INDEPENDENT_REGULATOR_KERNEL_PASSED' not in audit:
    report['status'] = 'AUDIT_INCOMPLETE'
else:
    report['status'] = 'PASSED'
    report['audit_declarations'] = int(re.search(
        r'INDEPENDENT_REGULATOR_DECLARATIONS (\d+)', audit).group(1))
    report['recursive_axioms'] = re.search(
        r'INDEPENDENT_REGULATOR_AXIOMS (\[[^\n]+\])', audit).group(1)
report['finished_utc'] = datetime.datetime.now(datetime.timezone.utc).isoformat()
save()
print('Verification report: ' + str(destination), flush=True)
sys.exit(0 if report['status'] == 'PASSED' else 1)
