#!/usr/bin/env python3
"""Compile every local proof module, one Lean process and one Lean thread at a time.

Run with `lake env python3 scripts/build_sequential.py`. Dependency packages must
already be present and built (normally from Mathlib's cache). This performs actual
Lean elaboration/kernel checks; it does not execute an external semantic comparator.
"""
from __future__ import annotations
import graphlib
import hashlib
import json
import os
import pathlib
import re
import subprocess
import sys
import time
from check_source import check, mask_comments_and_strings

def sha(path: pathlib.Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main() -> int:
    root = pathlib.Path(__file__).resolve().parents[1]
    os.chdir(root)
    scan = check(root)
    if not scan['passed']:
        print(json.dumps(scan, indent=2))
        return 1
    files = sorted((root / 'RequestProject').rglob('*.lean'))
    modules = {str(p.relative_to(root).with_suffix('')).replace('/', '.'): p for p in files}
    graph = {m: set(re.findall(r'^\s*(?:public\s+)?import\s+(RequestProject\.[\w.]+)',
                              mask_comments_and_strings(p.read_text()), re.M)) for m, p in modules.items()}
    missing = set().union(*graph.values()) - modules.keys()
    if missing:
        raise ValueError(f'missing local import modules: {sorted(missing)}')
    order = list(graphlib.TopologicalSorter(graph).static_order())
    frozen_sources = {m: sha(p) for m, p in modules.items()}
    destination = root / '.lake/build/lib/lean'
    logs = root / '.verification/logs'
    logs.mkdir(parents=True, exist_ok=True)
    env = {**os.environ, 'LEAN_NUM_THREADS': '1', 'OMP_NUM_THREADS': '1',
           'OPENBLAS_NUM_THREADS': '1', 'MKL_NUM_THREADS': '1'}
    version = subprocess.check_output(['lean', '--version'], text=True, env=env).strip()
    result = {'gate': 'all_project_modules_sequential', 'lean_version': version,
              'toolchain_sha256': sha(root / 'lean-toolchain'),
              'manifest_sha256': sha(root / 'lake-manifest.json'),
              'total': len(order), 'modules': [], 'passed': False}
    status = root / '.verification/build-status.json'
    for i, module in enumerate(order, 1):
        source = modules[module]
        relative = source.relative_to(root)
        if sha(source) != frozen_sources[module]:
            raise RuntimeError(f'Source changed after build snapshot: {relative}')
        target = destination / relative.with_suffix('.olean')
        target.parent.mkdir(parents=True, exist_ok=True)
        command = ['lean', '-j1', '-o', str(target), '-i', str(target.with_suffix('.ilean')), str(relative)]
        print(f'[{i}/{len(order)}] {module}', flush=True)
        start = time.monotonic()
        log = logs / (module + '.log')
        with log.open('w') as stream:
            completed = subprocess.run(command, env=env, stdout=stream, stderr=subprocess.STDOUT)
        source_unchanged = sha(source) == frozen_sources[module]
        result['modules'].append({'module': module, 'source_sha256': frozen_sources[module],
                                  'source_unchanged': source_unchanged,
                                  'command': command, 'exit_code': completed.returncode,
                                  'elapsed_seconds': round(time.monotonic() - start, 3),
                                  'log': str(log.relative_to(root))})
        status.write_text(json.dumps(result, indent=2) + '\n')
        if completed.returncode or not source_unchanged:
            print(log.read_text(), flush=True)
            if not source_unchanged:
                print(f'Source changed during compilation: {relative}', flush=True)
            return completed.returncode or 1
    if any(sha(p) != frozen_sources[m] for m, p in modules.items()):
        raise RuntimeError('A source changed during the build; no complete pass claimed')
    if (sha(root / 'lean-toolchain') != result['toolchain_sha256'] or
            sha(root / 'lake-manifest.json') != result['manifest_sha256']):
        raise RuntimeError('Toolchain or dependency lock changed during the build')
    result['passed'] = True
    status.write_text(json.dumps(result, indent=2) + '\n')
    print(f'All {len(order)} project modules compiled. Semantic comparator not run.', flush=True)
    return 0

if __name__ == '__main__':
    sys.exit(main())
