"""Static audit of the import closure of the 2026-10-21 Gate A targets.

Lists every worker and project-local (Iut/*) source in the closure with its sha256 and scans it
for `sorry`, `admit`, `axiom` declarations and `implemented_by` outside comments.
Usage (project root): python3 verification/source-faithful-restart/stage1-20261020b/closure_audit.py
"""
from pathlib import Path
import hashlib, json, re, sys

ROOT = Path.cwd()
SFR = ROOT / 'verification/source-faithful-restart'
DIRS = [SFR / 'workers' / d for d in ('shifts-she', 'hull-quotient', 'descent-ipl',
                                       'volume-comparison')] + [SFR]
TARGETS = ['ActualOriginalThetaConstructedMarkedPath', 'ActualOriginalThetaDecompositionValuation']
IMPORT = re.compile(r'^\s*(?:public\s+)?import\s+(\S+)', re.M)


def locate(m):
    rel = Path(*m.split('.')).with_suffix('.lean')
    for d in DIRS:
        if (d / rel).exists():
            return d / rel
    if m.split('.')[0] in ('Iut', 'Iut4Sec1') and (ROOT / rel).exists():
        return ROOT / rel
    return None


def strip_comments(t):
    t = re.sub(r'/-.*?-/', '', t, flags=re.S)
    return re.sub(r'--[^\n]*', '', t)


seen, order, external = set(), [], set()


def visit(m):
    if m in seen:
        return
    seen.add(m)
    p = locate(m)
    if p is None:
        external.add(m.split('.')[0])
        return
    for i in IMPORT.findall(p.read_text()):
        visit(i)
    order.append((m, p))


for t in TARGETS:
    visit(t)
bad = []
files = {}
for m, p in order:
    txt = p.read_text()
    code = strip_comments(txt)
    for pat in (r'\bsorry\b', r'\badmit\b', r'^\s*axiom\s', r'implemented_by'):
        if re.search(pat, code, re.M):
            bad.append((str(p.relative_to(ROOT)), pat))
    files[str(p.relative_to(ROOT))] = hashlib.sha256(p.read_bytes()).hexdigest()
res = {'targets': TARGETS, 'n_files': len(files),
       'n_worker': sum(1 for f in files if f.startswith('verification/')),
       'n_project': sum(1 for f in files if not f.startswith('verification/')),
       'external_packages': sorted(external), 'violations': bad, 'files': files}
out = SFR / 'stage1-20261020b/closure-audit.json'
out.write_text(json.dumps(res, indent=1, sort_keys=True))
print(json.dumps({k: v for k, v in res.items() if k != 'files'}, indent=1))
sys.exit(1 if bad else 0)
