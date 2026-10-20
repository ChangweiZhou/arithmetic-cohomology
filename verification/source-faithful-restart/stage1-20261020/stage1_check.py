"""Stage 1 scoped checker for worker modules (source-faithful route (b)).

Usage (from the project root):
    python3 verification/source-faithful-restart/stage1-20261020/stage1_check.py MODULE [MODULE ...]

For each requested worker module (a file NAME.lean in one of the worker directories),
computes its worker-import closure, first builds the needed library/package modules with
`lake build` (one process), then compiles each worker module in dependency order with
`lake env lean -Dwarn.sorry=true -o NAME.olean`, ONE process at a time.  A module whose
source hash, import-closure hashes and olean are unchanged since its last passing record is
not rebuilt.  Every compile writes NAME.log next to the source and a record (command, exit,
source/log sha256, elapsed) into stage1-20261020/check-records.json.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, os, re, subprocess, sys, time

ROOT = Path.cwd()
SFR = ROOT / 'verification/source-faithful-restart'
HERE = SFR / 'stage1-20261020'
DIRS = [SFR / 'stage1-20261020', SFR / 'workers/shifts-she', SFR / 'workers/hull-quotient',
        SFR / 'workers/descent-ipl', SFR / 'workers/volume-comparison', SFR]
RECORDS = HERE / 'check-records.json'


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def find(mod):
    for d in DIRS:
        p = d / (mod + '.lean')
        if p.exists():
            return p
    return None


def imports(p):
    out = []
    for line in p.read_text().splitlines():
        m = re.match(r'^\s*(public\s+)?import\s+(\S+)', line)
        if m:
            out.append(m.group(2))
    return out


def closure(targets):
    order, seen, lib = [], set(), set()

    def visit(m):
        if m in seen:
            return
        seen.add(m)
        p = find(m)
        if p is None:
            lib.add(m)
            return
        for i in imports(p):
            visit(i)
        order.append((m, p))
    for t in targets:
        visit(t)
    return order, sorted(lib)


def main():
    targets = sys.argv[1:]
    order, lib = closure(targets)
    recs = json.loads(RECORDS.read_text()) if RECORDS.exists() else {'records': []}
    libs = [m for m in lib if not m.startswith('Mathlib')]
    if libs:
        print('lake build', ' '.join(libs), flush=True)
        r = subprocess.run(['lake', 'build', *libs], cwd=ROOT, stdout=subprocess.PIPE,
                           stderr=subprocess.STDOUT, text=True)
        if r.returncode != 0:
            print(r.stdout[-4000:])
            sys.exit(r.returncode)
    env = dict(os.environ, LEAN_NUM_THREADS='1',
               LEAN_PATH=':'.join(str(d) for d in DIRS))
    hashes = {}
    for m, p in order:
        dep = sorted(hashes.get(i, '') for i in imports(p))
        key = hashlib.sha256((sha(p) + ''.join(dep)).encode()).hexdigest()
        hashes[m] = key
        olean = p.with_suffix('.olean')
        prev = [x for x in recs['records'] if x['module'] == m and x.get('closure_key') == key
                and x['exit_code'] == 0]
        if prev and olean.exists() and sha(olean) == prev[-1].get('olean_sha256'):
            print(f'{m}: unchanged passing record, not rebuilt', flush=True)
            continue
        log = p.with_suffix('.log')
        cmd = ['lake', 'env', 'lean', '--root=' + str(p.parent), '-DElab.async=false',
               '-Dwarn.sorry=true', '-o', str(olean), str(p)]
        start = time.monotonic()
        with log.open('w') as out:
            r = subprocess.run(cmd, cwd=ROOT, env=env, stdout=out, stderr=subprocess.STDOUT)
        rec = {'module': m, 'source': str(p.relative_to(ROOT)), 'source_sha256': sha(p),
               'closure_key': key, 'command': cmd[:-3] + ['-o', str(olean.relative_to(ROOT)),
                                                          str(p.relative_to(ROOT))],
               'exit_code': r.returncode, 'elapsed_seconds': round(time.monotonic() - start, 1),
               'log_sha256': sha(log),
               'olean_sha256': sha(olean) if olean.exists() and r.returncode == 0 else None,
               'finished_at': datetime.now(timezone.utc).isoformat()}
        recs['records'].append(rec)
        RECORDS.write_text(json.dumps(recs, indent=2) + '\n')
        text = log.read_text()
        print(f'{m}: exit {r.returncode} ({rec["elapsed_seconds"]}s)', flush=True)
        if text.strip():
            print(text[:6000], flush=True)
        if r.returncode != 0:
            sys.exit(r.returncode)


if __name__ == '__main__':
    main()
