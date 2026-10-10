#!/usr/bin/env python3
"""Run the ordinary Lake build through at most two official single-threaded Leans.

The temporary installation delegates every invocation to the pinned compiler;
only resource scheduling and the -j1 flag are added. No proof output or exit
status is substituted. Existing valid Lake cache entries may be reused.
"""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
OFFICIAL = Path.home() / '.elan/toolchains/leanprover--lean4---v4.28.0'
STATE = ROOT / '.verification/fixed-model-build'

def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

def main() -> int:
    STATE.mkdir(parents=True, exist_ok=True)
    capacity = (1 if sys.argv[1:] == ['--prepare-one-slot'] else
                int(os.environ.get('FIXED_MODEL_MAX_COMPILERS', '2')))
    if capacity not in (1, 2):
        raise ValueError('FIXED_MODEL_MAX_COMPILERS must be 1 or 2')
    (STATE / 'capacity').write_text(str(capacity))
    delegate = os.environ.get('FIXED_MODEL_SHARED_LEAN', str(OFFICIAL / 'bin/lean'))
    toolchain = STATE / 'toolchain'
    (toolchain / 'bin').mkdir(parents=True, exist_ok=True)
    for name in ('lib', 'include', 'src', 'share'):
        source, target = OFFICIAL / name, toolchain / name
        if source.exists() and not target.exists():
            target.symlink_to(source, target_is_directory=True)
    for source in (OFFICIAL / 'bin').iterdir():
        target = toolchain / 'bin' / source.name
        if source.name != 'lean' and not target.exists():
            target.symlink_to(source)
    wrapper = toolchain / 'bin/lean'
    wrapper.write_text('#!' + sys.executable + '\n' +
        'import fcntl, os, pathlib, subprocess, sys, time\n' +
        f'state = pathlib.Path({str(STATE)!r})\n' +
        'while True:\n'
        '    acquired = None\n'
        '    for index in range(int((state / "capacity").read_text())):\n'
        '        handle = (state / ("slot-" + str(index))).open("a")\n'
        '        try:\n'
        '            fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)\n'
        '            acquired = handle\n'
        '            break\n'
        '        except BlockingIOError:\n'
        '            handle.close()\n'
        '    if acquired is not None:\n'
        '        break\n'
        '    time.sleep(0.2)\n' +
        f'compiler = {delegate!r}\n' +
        'command = [compiler, "-j1", *sys.argv[1:]]\n'
        'try:\n'
        '    result = subprocess.run(command)\n'
        '    sys.exit(result.returncode)\n'
        'finally:\n'
        '    acquired.close()\n')
    wrapper.chmod(0o755)
    if sys.argv[1:] in (['--prepare'], ['--prepare-one-slot']):
        print(wrapper)
        return 0
    paths = sorted((ROOT / 'RequestProject').rglob('*.lean'))
    paths += [ROOT / 'lean-toolchain', ROOT / 'lake-manifest.json', ROOT / 'lakefile.toml']
    frozen = {str(p.relative_to(ROOT)): digest(p) for p in paths}
    report = {
        'scope': 'Ordinary full default-target Lake build, with valid cache reuse',
        'maximum_compiler_processes': capacity,
        'compiler_threads': 1,
        'lake_scheduler_threads': capacity,
        'official_compiler': str(OFFICIAL / 'bin/lean'),
        'resource_delegate': delegate,
        'compiler_sha256': digest(OFFICIAL / 'bin/lean'),
        'source_hashes': frozen,
        'passed': False,
    }
    command = [str(OFFICIAL / 'bin/lake'), '--no-cache', 'build', *sys.argv[1:]]
    report['command'] = command
    environment = {**os.environ, 'LEAN_SYSROOT': str(toolchain),
                   'LAKE_OVERRIDE_LEAN': 'true', 'LEAN_NUM_THREADS': str(capacity),
                   'OMP_NUM_THREADS': '1', 'OPENBLAS_NUM_THREADS': '1'}
    log = STATE / 'lake-build.log'
    with log.open('w') as stream:
        completed = subprocess.run(command, cwd=ROOT, env=environment,
                                   stdout=stream, stderr=subprocess.STDOUT)
    report['exit_code'] = completed.returncode
    report['source_unchanged'] = all(digest(ROOT / p) == h for p, h in frozen.items())
    report['passed'] = completed.returncode == 0 and report['source_unchanged']
    (STATE / 'CHECKS.json').write_text(json.dumps(report, indent=2) + '\n')
    print(log.read_text())
    print(json.dumps({k: v for k, v in report.items() if k != 'source_hashes'}, indent=2))
    return 0 if report['passed'] else completed.returncode or 1

if __name__ == '__main__':
    raise SystemExit(main())
