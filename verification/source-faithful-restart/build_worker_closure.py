"""Compile a worker module and its worker import closure, in dependency order.

Usage: python3 build_worker_closure.py <ModuleName> [<ModuleName> ...]

Worker modules are resolved by module name inside the four worker directories and
`verification/source-faithful-restart`.  Every other import is expected to come from the
lake environment (`Iut`, `Mathlib`, pinned packages), which must already be built.
Compiled `.olean` files go to `verification/source-faithful-restart/.worker-build/`
(ignored by git).  A module is recompiled when its source or one of its worker
dependencies is newer than its `.olean`.  Exit status is non-zero on the first failure.
"""
from pathlib import Path
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = HERE / '.worker-build'
DIRS = [HERE / 'workers' / d for d in ('shifts-she', 'hull-quotient', 'descent-ipl',
                                       'volume-comparison')] + [HERE]
OPTIONS = ['-DElab.async=false', '-Dwarn.sorry=true']
IMPORT = re.compile(r'^\s*(?:public\s+)?import\s+(\S+)', re.M)


def locate(module):
    rel = Path(*module.split('.')).with_suffix('.lean')
    for d in DIRS:
        if (d / rel).exists():
            return d, d / rel
    return None


def imports(path):
    text = path.read_text()
    head = text.split('\n/-!', 1)[0] if '\n/-!' in text else text[:4000]
    return IMPORT.findall(head)


def closure(targets):
    order, seen = [], set()

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        loc = locate(m)
        if loc is None:
            return
        for i in imports(loc[1]):
            visit(i)
        order.append(m)

    for t in targets:
        visit(t)
    return order


def main():
    targets = sys.argv[1:]
    lean = subprocess.check_output(['lake', 'env', 'which', 'lean'], cwd=ROOT, text=True).strip()
    paths = subprocess.check_output(['lake', 'env', 'printenv', 'LEAN_PATH'], cwd=ROOT,
                                    text=True).strip()
    env = os.environ.copy()
    env['LEAN_PATH'] = str(OUT) + ':' + paths
    OUT.mkdir(exist_ok=True)
    order = closure(targets)
    stamp = {}
    for m in order:
        d, src = locate(m)
        out = OUT / Path(*m.split('.')).with_suffix('.olean')
        deps = [i for i in imports(src) if locate(i) is not None]
        newest = max([src.stat().st_mtime] + [stamp[i] for i in deps])
        if out.exists() and out.stat().st_mtime >= newest:
            stamp[m] = out.stat().st_mtime
            continue
        out.parent.mkdir(parents=True, exist_ok=True)
        print('Compiling ' + m, flush=True)
        r = subprocess.run([lean, '--root=' + str(d), *OPTIONS, str(src), '-o', str(out)],
                           cwd=ROOT, env=env, capture_output=True, text=True)
        sys.stdout.write(r.stdout + r.stderr)
        if r.returncode != 0:
            if out.exists():
                out.unlink()
            print('FAILED ' + m)
            sys.exit(1)
        stamp[m] = out.stat().st_mtime
    print('OK: %d worker modules in closure' % len(order))


if __name__ == '__main__':
    main()
