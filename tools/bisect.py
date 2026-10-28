#!/usr/bin/env python3
# usage: bisect.py FILE DECL_START_SUBSTRING [jobs]
# Cuts the proof of the declaration after each top-level (2-space) tactic,
# inserting `sorry`, drops everything after the declaration, runs lean on
# each variant in parallel and reports error/time for each cut.
# By default the proofs of all EARLIER theorems in the file are replaced by sorry
# (definitions kept), so each probe checks only the declaration under study.
# Set BISECT_FULL=1 to keep earlier proofs.
import sys, subprocess, os, time, re, concurrent.futures as cf
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sorry_prefix import sorry_proofs
FAST = os.environ.get('BISECT_FULL') != '1'  # default: earlier theorem proofs -> sorry
src, marker = sys.argv[1], sys.argv[2]
jobs = int(sys.argv[3]) if len(sys.argv) > 3 else 3
SEL = [int(x) for x in sys.argv[4].split(',')] if len(sys.argv) > 4 else None
s = open(src).read()
a = s.index(marker)
# end of declaration: next line starting with non-space after a blank line
m = re.compile(r'\n(?=(/--|theorem |lemma |def |private |set_option |end |section |variable |noncomputable def |@\[|abbrev |instance |omit |include ))').search(s, a + len(marker))
b = m.start() if m else len(s)
decl = s[a:b]
lines = decl.split('\n')
by = next(i for i, l in enumerate(lines) if l.rstrip().endswith(':= by'))
cuts = [i for i in range(by + 1, len(lines)) if lines[i].startswith('  ') and not lines[i].startswith('   ')]
tail = '\n'
ends = re.findall(r'^end .*$', s[b:], re.M)
tail += '\n'.join(ends) + '\n'
d = os.path.dirname(os.path.abspath(src))
def run(k):
    cut = cuts[k]
    v = (sorry_proofs(s[:a]) if FAST else s[:a]) + '\n'.join(lines[:cut]) + '\n  sorry\n' + tail
    fn = os.path.join(d, 'ScratchBis%d.lean' % k)
    open(fn, 'w').write(v)
    t = time.time()
    p = subprocess.run(['/home/user/rrwork/slot.sh', 'timeout', '590', 'lake', 'env', 'lean', '-DmaxRecDepth=4096',
                        '-DsynthInstance.maxHeartbeats=400000', fn], capture_output=True, text=True,
                       cwd=os.path.dirname(d))
    out = p.stdout + p.stderr
    errs = [l for l in out.split('\n') if 'error' in l]
    return k, cut, time.time() - t, errs[:2], lines[cut - 1].strip()[:70]
with cf.ThreadPoolExecutor(jobs) as ex:
    for k, cut, dt, errs, ln in sorted(ex.map(run, ([k for k in SEL if k < len(cuts)] if SEL else range(len(cuts))))):
        print(f'cut {k} (before line {cut}) {dt:.0f}s last="{ln}" errs={errs}', flush=True)
