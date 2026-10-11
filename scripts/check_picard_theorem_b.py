"""Build and audit nine PicardTheoremBFromStableModel producer modules."""
from pathlib import Path
import datetime
import hashlib
import json
import os
import re
import subprocess
import sys

repo = Path(__file__).resolve().parent.parent
report = repo / 'docs/Parshin/PICARD_THEOREM_B_FROM_STABLE_MODEL_2026-10-09.verification.json'
log = repo / 'docs/Parshin/PICARD_THEOREM_B_FROM_STABLE_MODEL_2026-10-09.focused-check.txt'
module = 'RequestProject.Parshin.PicardTheoremBFromStableModel.Audit'

def uncomment(source):
    out = []
    i = depth = 0
    while i < len(source):
        if source[i:i+2] == '/-':
            depth += 1
            i += 2
        elif depth and source[i:i+2] == '-/':
            depth -= 1
            i += 2
        elif depth:
            if source[i] == '\n':
                out.append('\n')
            i += 1
        elif source[i:i+2] == '--':
            n = source.find('\n', i)
            i = len(source) if n < 0 else n
        else:
            out.append(source[i])
            i += 1
    return ''.join(out)

closure = {}
pending = [repo / (module.replace('.', '/') + '.lean')]
while pending:
    path = pending.pop()
    name = str(path.relative_to(repo))
    if name in closure:
        continue
    code = uncomment(path.read_text())
    closure[name] = path
    for line in re.findall(r'^\s*(?:public\s+)?import\s+(.+)$', code, re.M):
        for imp in line.split():
            dep = repo / (imp.replace('.', '/') + '.lean')
            if dep.exists():
                pending.append(dep)
    if re.search(r'\b(?:sorry|admit|sorryAx|native_decide|unsafe|implemented_by)\b|^\s*axiom\s', code, re.M):
        raise RuntimeError('Forbidden proof escape in ' + name)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def hashes(paths):
    return {str(path.relative_to(repo)): sha(path) for path in sorted(paths)}

archive = repo / 'docs/Parshin/sources/picard_theorem_b_20261009'
expected_archive = json.loads((archive / 'SOURCE_HASHES.json').read_text())['files']
for name, digest in expected_archive.items():
    if sha(archive / name) != digest:
        raise RuntimeError('Archive checksum mismatch: ' + name)
archive_hashes = hashes(archive.iterdir())

sources = hashes(closure.values())
configs = [repo / name for name in ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain']]
config_hashes = hashes(configs)
chain = [Path('/Users/pencilbard/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lean'),
         repo / '.verification/fixed-model-build/toolchain/bin/lean',
         Path('/private/tmp/parshin-sparkie-merge-prep/compile-runtime/lean')]
chain_hashes = {str(path): sha(path) for path in chain}
command = ['/Users/pencilbard/.elan/toolchains/leanprover--lean4---v4.28.0/bin/lake',
           '--no-cache', 'build', module]
env = os.environ.copy()
settings = {'LAKE_OVERRIDE_LEAN': 'true',
            'LEAN_SYSROOT': str(repo / '.verification/fixed-model-build/toolchain')}
env.update(settings)
started = datetime.datetime.now(datetime.timezone.utc).isoformat()
head_start = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=repo, text=True).strip()
with log.open('w') as stream:
    result = subprocess.run(command, cwd=repo, stdout=stream, stderr=subprocess.STDOUT, env=env)
output = log.read_text()
unchanged = (sources == hashes(closure.values()) and config_hashes == hashes(configs)
             and chain_hashes == {str(path): sha(path) for path in chain}
             and archive_hashes == hashes(archive.iterdir()))
counts = {name: int(n) for name, n in
          re.findall(r'PARSHIN_PICARD_THEOREM_B_FROM_STABLE_MODEL_MODULE (\S+) (\d+)', output)}
totals = re.findall(r'PARSHIN_PICARD_THEOREM_B_FROM_STABLE_MODEL_TOTAL_DECLARATIONS (\d+)', output)
axioms = re.findall(r'PARSHIN_PICARD_THEOREM_B_FROM_STABLE_MODEL_AXIOMS (\[[^\n]+\])', output)
jobs = re.findall(r'Build completed successfully \((\d+) jobs\)', output)
passed = (result.returncode == 0 and 'PANIC' not in output and unchanged
          and len(counts) == 9 and bool(totals)
          and int(totals[-1]) == sum(counts.values())
          and 'PARSHIN_PICARD_THEOREM_B_FROM_STABLE_MODEL_KERNEL_PASSED' in output)
receipt = {
    'scope': 'Distinct local orders give genuine series independence; actual separating-pole kernel gives dimension six; finite flat local modules acquire bases from reduction by Nakayama; faithfully flat denominator descent; literal symmetric-algebra products acquire a six-generator basis; actual-map Petri matrix and determinant from product identities; constructed basis coordinate frames induce the commuting diagram and actual cokernel; doubled quotient length; alternating Hodge wedge with translation. Actual stable model, normal-surface reflexive section extension, geometric normalization, Riemann-Roch and pushforward base change remain uninstantiated.',
    'archive_hashes': archive_hashes,
    'environment': settings, 'command': command, 'started_at_utc': started,
    'completed_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'head_at_start': head_start,
    'head_at_end': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=repo, text=True).strip(),
    'exit_code': result.returncode, 'jobs': int(jobs[-1]) if jobs else None,
    'kernel_audit': {'module_counts': counts,
                     'declarations': int(totals[-1]) if totals else None,
                     'axioms': axioms[-1] if axioms else None,
                     'all_new_declarations_kernel_checked': passed},
    'local_import_closure_hashes': sources, 'config_hashes': config_hashes,
    'compiler_execution_chain_sha256': chain_hashes,
    'source_scan': {'files': len(closure), 'forbidden_proof_escapes': 0},
    'source_config_compiler_hashes_unchanged': unchanged,
    'log': str(log.relative_to(repo)), 'log_sha256': sha(log),
    'compiler_threads': 1, 'maximum_compiler_processes': 2, 'passed': passed,
}
report.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
print(json.dumps({key: receipt[key] for key in
                 ['passed', 'exit_code', 'jobs', 'kernel_audit', 'source_scan',
                  'source_config_compiler_hashes_unchanged']}, indent=2))
if not passed:
    print(output[-6500:])
    sys.exit(1)
