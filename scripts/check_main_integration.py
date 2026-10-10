"""Audit kernel-checking and axioms for the selected non-Parshin producer modules."""
from pathlib import Path
import hashlib
import json
import os
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
STATE = ROOT / (sys.argv[1] if len(sys.argv) > 1 else 'verification/main-integration-20261010')
OFFICIAL = Path.home() / '.elan/toolchains/leanprover--lean4---v4.28.0/bin'

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main():
    selection = json.loads((STATE / 'selection.json').read_text())
    files = [ROOT / e['path'] for e in selection['selection'] if e['path'].endswith('.lean')]
    files += [ROOT / p for p in ('lakefile.toml', 'lake-manifest.json', 'lean-toolchain')]
    files += [STATE / 'MainIntegrationAudit.lean']
    frozen = {str(p.relative_to(ROOT)): sha(p) for p in files}
    command = [str(OFFICIAL / 'lake'), 'env', 'lean', '-j1',
               str((STATE / 'MainIntegrationAudit.lean').relative_to(ROOT))]
    env = {**os.environ, 'LEAN_SYSROOT': str(ROOT / '.verification/fixed-model-build/toolchain'),
           'LAKE_OVERRIDE_LEAN': 'true', 'LEAN_NUM_THREADS': '1'}
    start = time.monotonic()
    log = STATE / 'axiom-audit.log'
    with log.open('w') as out:
        completed = subprocess.run(command, cwd=ROOT, env=env, stdout=out, stderr=subprocess.STDOUT)
    output = log.read_text()
    counts = {m: int(n) for m, n in re.findall(r'MAIN_INTEGRATION_MODULE (\S+) (\d+)', output)}
    totals = re.findall(r'MAIN_INTEGRATION_TOTAL_DECLARATIONS (\d+)', output)
    axioms = re.findall(r'MAIN_INTEGRATION_AXIOMS (\[[^\n]+\])', output)
    unchanged = all(sha(ROOT / p) == h for p, h in frozen.items())
    expected = sum(e['path'].endswith('.lean') and not e['path'].endswith('Audit.lean')
                   for e in selection['selection'])
    passed = (completed.returncode == 0 and unchanged and len(counts) == expected
              and bool(totals) and int(totals[-1]) == sum(counts.values())
              and 'MAIN_INTEGRATION_KERNEL_PASSED' in output and 'error:' not in output
              and 'PANIC' not in output)
    report = {'passed': passed, 'exit_code': completed.returncode,
              'elapsed_seconds': round(time.monotonic() - start, 3),
              'command': command, 'head': subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=ROOT, text=True).strip(),
              'source_config_hashes': frozen, 'source_config_unchanged': unchanged,
              'module_counts': counts, 'declarations': int(totals[-1]) if totals else None,
              'axioms': axioms[-1] if axioms else None, 'log_sha256': sha(log),
              'compiler_sha256': sha(OFFICIAL / 'lean'),
              'scope': 'Every originating declaration in selected producer/assembly modules; dedicated imported audits are built separately by the default Lake target.'}
    (STATE / 'axiom-audit.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k not in ('source_config_hashes', 'module_counts')}, indent=2))
    if not passed:
        print(output[-6000:])
    return 0 if passed else 1

if __name__ == '__main__':
    sys.exit(main())
