#!/usr/bin/env python3
"""Fresh S5C DRR local import-closure build with exact-source receipts.

Run in admitted serial batches using the existing shared compiler-slot runner.
Historical S4 receipts are never counted as fresh S5C compilation. No whole-repository
build is claimed. The pinned external Mathlib/dependency cache is checked separately.
"""
import argparse
import datetime
import hashlib
import json
import pathlib
import re
import shutil
import subprocess
import sys

from check_source import FORBIDDEN, mask_comments_and_strings
from check_axioms import check as check_axioms

p = argparse.ArgumentParser()
p.add_argument('--batch-size', type=int, default=4)
p.add_argument('--summarize-only', action='store_true')
p.add_argument('--runner', type=pathlib.Path,
               help='Path to the shared, admission-guarded focused Lean runner')
a = p.parse_args()
root = pathlib.Path(__file__).resolve().parents[1]
out = root / 'verification/drr-algebra'
out.mkdir(parents=True, exist_ok=True)
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
write = lambda name, value: (out / name).write_text(json.dumps(value, indent=2) + '\n')
modules = {'.'.join(p.relative_to(root).with_suffix('').parts): p
           for p in (root / 'RequestProject').rglob('*.lean')}
deps = {n: re.findall(r'^\s*(?:public\s+)?import\s+(RequestProject\.[\w.]+)',
                     mask_comments_and_strings(p.read_text()), re.M)
        for n, p in modules.items()}
order = []
seen = set()
def visit(n):
    if n in seen:
        return
    seen.add(n)
    for d in deps[n]:
        visit(d)
    order.append(n)
for n in sorted(modules):
    if n.startswith('RequestProject.DRR.'):
        visit(n)
frozen = {str(modules[n].relative_to(root)): sha(modules[n]) for n in order}
configs = {n: sha(root / n) for n in ['lean-toolchain', 'lake-manifest.json', 'lakefile.toml']}
assert configs['lean-toolchain'] == 'db7bb24b756d745bbde83fe92718b51bd3625dae3701ba0f598d0eedcd3f3028'
assert configs['lake-manifest.json'] == '116c6ef00aa899fb38c08c5e4c92c0e434d0e7f9d574fcb5d4d42cc90ffb07cb'
compiler = json.loads((root / '.verification/lean-compiler-env.json').read_text())
assert sha(pathlib.Path(compiler['lean_executable'])) == compiler['lean_executable_sha256']
mathlib = subprocess.check_output(['git', '-C', str(root / '.lake/packages/mathlib'),
                                  'rev-parse', 'HEAD'], text=True).strip()
assert mathlib == '8f9d9cff6bd728b17a24e163c9402775d9e6a365'
write('SOURCE_HASHES.json', frozen)
write('DEPENDENCY_GRAPH.json', {n: deps[n] for n in order})
write('PINNED_ENVIRONMENT.json', {'configuration_sha256': configs,
      'lean_executable_sha256': compiler['lean_executable_sha256'],
      'lean_version': compiler['lean_version'], 'mathlib_commit': mathlib,
      'environment_capture_sha256': sha(root / '.verification/lean-compiler-env.json'),
      'exported_cache_manifest_sha256': sha(pathlib.Path('/tmp/arithmetic-mathlib-exported-8f9d9cff/MANIFEST.json'))})
findings = []
for n in order:
    code = mask_comments_and_strings(modules[n].read_text())
    for m in FORBIDDEN.finditer(code):
        findings.append({'source': str(modules[n].relative_to(root)),
                         'line': code.count('\n', 0, m.start()) + 1, 'token': m.group()})
scan = {'passed': not findings, 'scope': 'Complete DRR local source import closure',
        'files_scanned': len(order), 'findings': findings}
write('SOURCE_SCAN.json', scan)
assert scan['passed'], findings

def current_receipt(n):
    rp = root / 'verification/focused-runs/receipts' / (n + '.json')
    if not rp.exists():
        return None
    row = json.loads(rp.read_text())
    if row.get('exit_code') != 0 or not row.get('terminal') or not row.get('inputs_unchanged'):
        return None
    if not any(str(root / 'verification/focused-runs/artifact-staging') in x
               for x in row.get('command', [])):
        return None
    if not row.get('source_unchanged') or row.get('source_sha256') != sha(modules[n]):
        return None
    required = set(configs)
    todo = [n]
    while todo:
        d = todo.pop()
        rel = str(modules[d].relative_to(root))
        if rel in required:
            continue
        required.add(rel)
        todo.extend(deps[d])
    if set(row.get('project_import_source_hashes', {})) != required:
        return None
    if row.get('cached_lake_env_sha256') != sha(root / '.verification/lean-compiler-env.json'):
        return None
    if any(not (root / k).exists() or sha(root / k) != v
           for k, v in row.get('project_import_source_hashes', {}).items()):
        return None
    arts = row.get('artifact_sha256', {})
    if not arts or any(not (root / k).exists() or sha(root / k) != v for k, v in arts.items()):
        return None
    log = root / row['log']
    if not log.exists():
        return None
    dependency_artifacts = {}
    for dep in deps[n]:
        dependency = current_receipt(dep)
        if dependency is None or dependency['completed_at_utc'] > row['started_at_utc']:
            return None
        dependency_artifacts[dep] = dependency['olean_sha256']
    if '#print axioms' in modules[n].read_text():
        result = check_axioms(modules[n].read_text(), log.read_text())
        write('AXIOM_AUDIT.json', result)
        if not result['passed']:
            return None
    return {**row, 'receipt_sha256': sha(rp), 'log_sha256': sha(log),
            'direct_project_import_olean_sha256': dependency_artifacts,
            'all_local_dependencies_fresh_before_this_compilation': True}

compiled = 0
rows = []
for n in order:
    row = current_receipt(n)
    if row is None and not a.summarize_only and compiled < a.batch_size:
        src = str(modules[n].relative_to(root))
        print('Checking ' + n, flush=True)
        assert a.runner is not None and a.runner.is_file(), 'Supply the shared compiler runner'
        cmd = [sys.executable, str(a.runner.resolve()),
               src, '--slot', '1', '--cached-env', '--import-cache']
        with (out / (n + '.runner.log')).open('w') as stream:
            code = subprocess.call(cmd, cwd=root, stdout=stream, stderr=subprocess.STDOUT)
        if code:
            print((out / (n + '.runner.log')).read_text(), flush=True)
            break
        compiled += 1
        row = current_receipt(n)
        assert row is not None, n
    if row is not None:
        rows.append(row)
    else:
        print('Pending fresh compilation: ' + n, flush=True)

rows = [row for n in order if (row := current_receipt(n)) is not None]
all_unchanged = all(sha(root / k) == v for k, v in {**frozen, **configs}.items())
artifacts = {k: v for row in rows for k, v in row['artifact_sha256'].items()}
(out / 'logs').mkdir(exist_ok=True)
for row in rows:
    target = out / 'logs' / (row['module'] + '.log')
    shutil.copyfile(root / row['log'], target)
    assert sha(target) == row['log_sha256']
    row['packaged_log'] = str(target.relative_to(root))
write('ARTIFACT_HASHES.json', artifacts)
write('COMPILE_RECEIPTS.json', rows)
status = {'scope': 'Complete RequestProject.DRR local import closure; not a whole-repository build',
          'starting_commit': 'eba691eab19a72d7196d33d5c8ca0d1f8f65f142',
          'branch': 'iteration-9-sparkie-drr-algebra',
          'checked_at_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'target_module_count': len(order), 'fresh_matched_module_count': len(rows),
          'new_compilations_this_batch': compiled, 'source_and_configs_unchanged': all_unchanged,
          'source_scan_passed': scan['passed'],
          'passed': len(rows) == len(order) and all_unchanged and scan['passed'],
          'whole_repository_build': 'not_run',
          'historical_receipts_counted_as_fresh': False}
external_path = out / 'EXTERNAL_CACHE_CHECK.json'
external = json.loads(external_path.read_text()) if external_path.exists() else {}
status['external_cache_verified'] = external.get('passed') is True
status['passed'] = status['passed'] and status['external_cache_verified']
status['terminal'] = status['passed']
write('CHECKS.json', status)
print(json.dumps(status, indent=2), flush=True)
sys.exit(0 if status['passed'] or (compiled and all_unchanged) else 1)
