"""Targeted parallel build of the import closure of selected Gate-A worker modules.

Usage: python3 scripts/gate_a_build.py [-j N] Module [Module ...]

Resolution order follows the existing gate-A checker: worker directories (hull-quotient first),
the corrected vendored formal-scheme library (the primary `formal-schemes` package is never
used), the project root, then the pinned library packages. Already compiled Mathlib/batteries/...
artifacts are reused. Every other missing module is compiled from source once into `.gate-build`
(ignored by git) and reused on later invocations when its source and direct-import artifacts are
unchanged.
"""
from pathlib import Path
import sys, os, re, json, hashlib, subprocess, time
from concurrent.futures import ThreadPoolExecutor, FIRST_COMPLETED, wait

ROOT = Path(__file__).resolve().parents[1]
SFR = ROOT / 'verification/source-faithful-restart'
HQ = SFR / 'workers/hull-quotient'
VENDOR = HQ / 'vendor/inversion-chain'
OUT = ROOT / '.gate-build'
PKG = ROOT / '.lake/packages'
DIRS = [HQ] + [SFR / 'workers' / d for d in ('shifts-she', 'descent-ipl', 'volume-comparison')] \
    + [SFR, VENDOR, ROOT]
PKGS = [p for p in sorted(PKG.iterdir()) if p.name != 'formal-schemes']
PREBUILT = [p / '.lake/build/lib/lean' for p in PKGS if (p / '.lake/build/lib/lean').is_dir()]
sys.path.insert(0, str(SFR / 'local-continuation-20261020'))
from check import imports  # comment-aware import lexer used by the existing checkers


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def rel(m):
    return Path(*m.split('.'))


def prebuilt(m):
    for d in PREBUILT:
        o = d / rel(m).with_suffix('.olean')
        if o.exists():
            return o
    return None


def source(m):
    r = rel(m).with_suffix('.lean')
    for d in DIRS:
        if (d / r).is_file():
            return d, d / r
    for p in PKGS:
        if (p / r).is_file():
            return p, p / r
    return None, None


def package_options(root):
    import tomllib
    f = Path(root) / 'lakefile.toml'
    if not f.exists():
        return []
    opts = tomllib.loads(f.read_text()).get('leanOptions', {})
    out = []

    def walk(prefix, d):
        for k, v in d.items():
            if isinstance(v, dict):
                walk(prefix + k + '.', v)
            else:
                v = ('true' if v else 'false') if isinstance(v, bool) else str(v)
                out.append('-D%s%s=%s' % (prefix, k, v))
    walk('', opts)
    return out


def mirror_prebuilt_artifacts(packages, out, from_source):
    """Retain complete pinned namespaces without re-resolving every link's ancestors."""
    resolved_directories = {}
    ensured_directories = set()
    for package in packages:
        for original in package.rglob('*'):
            if not original.is_file() or not ('.olean' in original.name or original.suffix == '.ir'):
                continue
            relative = original.relative_to(package)
            stem = str(relative).split('.olean', 1)[0] if '.olean' in original.name else str(relative.with_suffix(''))
            module = stem.replace(os.sep, '.')
            if module in from_source:
                continue
            if original.is_symlink():
                target = original.resolve()
            else:
                if original.parent not in resolved_directories:
                    resolved_directories[original.parent] = original.parent.resolve()
                target = resolved_directories[original.parent] / original.name
            link = out / relative
            if link.parent not in ensured_directories:
                link.parent.mkdir(parents=True, exist_ok=True)
                ensured_directories.add(link.parent)
            if link.is_symlink():
                # Existing mirrors use absolute resolved targets. Reading that target
                # avoids two full ancestor walks for every artifact on every check.
                if link.readlink() == target or link.resolve() == target:
                    continue
                link.unlink()
            if not link.exists():
                link.symlink_to(target)


def main():
    args = sys.argv[1:]
    jobs = 1
    if args and args[0] == '-j':
        jobs = int(args[1]); args = args[2:]
    if not args or not 1 <= jobs <= 2:
        raise SystemExit('Provide targets and use 1 or 2 build jobs')
    # `lake env` would try to re-clone source-only restored packages (they are not git checkouts),
    # so the pinned toolchain's `lean` is resolved through elan instead.
    lean = os.environ.get('GATE_A_LEAN') or subprocess.check_output(['elan', 'which', 'lean'], cwd=ROOT, text=True).strip()
    pinned = (ROOT / 'lean-toolchain').read_text().strip()
    version = subprocess.check_output([lean, '--version'], cwd=ROOT, text=True).strip()
    expected = pinned.rsplit(':v', 1)[-1]
    if ':v' not in pinned or not re.search(r'\bversion\s+' + re.escape(expected) + r'(?=[, )]|$)', version):
        raise SystemExit('Compiler does not match pinned toolchain: ' + pinned + '; got ' + version)
    env = dict(os.environ, LEAN_PATH=':'.join(map(str, [OUT] + PREBUILT)))
    deps, info = {}, {}
    stack = list(args)
    while stack:
        m = stack.pop()
        if m in info:
            continue
        pb = prebuilt(m)
        if pb is not None and source(m)[0] not in DIRS:
            info[m] = ('pre', pb); deps[m] = []; continue
        root, src = source(m)
        if src is None:
            raise SystemExit('unresolved module ' + m)
        info[m] = ('src', root, src)
        deps[m] = imports(src)
        stack.extend(deps[m])
    todo = [m for m in info if info[m][0] == 'src']
    print(f'closure: {len(info)} modules, {len(todo)} from source', flush=True)
    stamp_file = OUT / 'stamps.json'
    stamps = json.loads(stamp_file.read_text()) if stamp_file.exists() else {}
    done = {m for m in info if info[m][0] == 'pre'}
    # A partial namespace in OUT shadows every later search root, including
    # transitive imports of prebuilt modules. Mirror complete pinned package
    # artifact trees, retaining modules selected for compilation from source.
    from_source = {m for m in info if info[m][0] == 'src'}
    mirror_prebuilt_artifacts(PREBUILT, OUT, from_source)
    keys = {m: sha(info[m][1]) for m in done}
    context = [sha(lean), sha(ROOT / 'lean-toolchain'), sha(ROOT / 'lake-manifest.json')]

    def key(m):
        d = {n: keys[n] for n in deps[m]}
        return hashlib.sha256(json.dumps([sha(info[m][2]), d, context, package_options(info[m][1])], sort_keys=True).encode()).hexdigest()

    def compile_(m):
        _, root, src = info[m]
        o = OUT / rel(m).with_suffix('.olean')
        o.parent.mkdir(parents=True, exist_ok=True)
        # A module can move from a prebuilt dependency to a source target between
        # invocations. Never let compiler output overwrite a pinned cache through
        # one of the artifact links created above.
        for suffix in ('.olean', '.olean.private', '.olean.server', '.ilean', '.ir'):
            artifact = OUT / rel(m).with_suffix(suffix)
            if artifact.is_symlink():
                artifact.unlink()
        log = OUT / 'logs' / (m + '.log')
        log.parent.mkdir(parents=True, exist_ok=True)
        t = time.monotonic()
        worker = root in DIRS[:5] or root == VENDOR
        lib = [] if worker else package_options(root)
        cmd = [lean, '--root=' + str(root), *lib, '-DrelaxedAutoImplicit=false', '-DmaxErrors=20', '-Dwarn.sorry=true', str(src),
               '-o', str(o), '-i', str(o.with_suffix('.ilean'))]
        with log.open('w') as f:
            r = subprocess.run(cmd, cwd=ROOT, env=env, stdout=f, stderr=subprocess.STDOUT)
        return m, r.returncode, round(time.monotonic() - t, 1), log

    pending = set(todo)
    running = {}
    failed = []
    with ThreadPoolExecutor(jobs) as ex:
        while pending or running:
            progress = True
            while progress and len(running) < jobs:
                progress = False
                ready = [m for m in pending if all(d in done for d in deps[m])]
                for m in ready:
                    if len(running) >= jobs:
                        break
                    k = key(m)
                    o = OUT / rel(m).with_suffix('.olean')
                    pending.discard(m)
                    if isinstance(stamps.get(m), dict) and stamps[m].get('key') == k and o.exists() and stamps[m].get('olean_sha256') == sha(o):
                        keys[m] = sha(o); done.add(m); progress = True; continue
                    running[ex.submit(compile_, m)] = (m, k)
            if not running:
                if pending and not failed:
                    print('blocked:', sorted(pending)[:20], flush=True)
                break
            fin, _ = wait(list(running), return_when=FIRST_COMPLETED)
            for f in fin:
                m, k = running.pop(f)
                _, rc, sec, log = f.result()
                text = log.read_text()
                o = OUT / rel(m).with_suffix('.olean')
                if rc == 0 and o.exists() and not re.search(r"declaration uses [‘']sorry[’']", text):
                    keys[m] = sha(o); done.add(m); stamps[m] = {'key': k, 'olean_sha256': keys[m]}
                    temporary = stamp_file.with_suffix('.tmp')
                    temporary.write_text(json.dumps(stamps, indent=1))
                    temporary.replace(stamp_file)
                    warn = ' (declaration uses sorry!)' if 'declaration uses \'sorry\'' in text else ''
                    print(f'PASS {m} {sec}s{warn}', flush=True)
                else:
                    o.unlink(missing_ok=True)
                    o.with_suffix('.ilean').unlink(missing_ok=True)
                    stamps.pop(m, None)
                    failed.append(m)
                    print(f'FAIL {m} {sec}s\n' + text[-6000:], flush=True)
    if failed:
        raise SystemExit('failed: ' + ' '.join(failed))
    if pending:
        raise SystemExit('blocked targets: ' + ' '.join(sorted(pending)))
    print('all targets built', flush=True)


if __name__ == '__main__':
    main()
