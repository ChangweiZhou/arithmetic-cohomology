"""Replace local instances whose values mention non-inferable section variables by
explicit letI lines in each later declaration statement and body.
Usage: python3 letigeneric.py FILE  (instance lines are given on stdin, one per block,
separated by a line '---'; only declarations after the last such instance are changed)."""
import re, sys
sys.path.insert(0, __file__.rsplit('/',1)[0])
import letisigma as L
f = sys.argv[1]
blocks = [b.strip('\n') for b in sys.stdin.read().split('\n---\n') if b.strip()]
s = open(f).read()
last = 0
lets = []
for b in blocks:
    i = s.index(b)
    s = s[:i] + s[i+len(b)+1:]
    last = max(last, i)
    lets.append("letI" + b[len("local instance"):].replace("\n  ", " "))
head, tail = s[:last], s[last:]
L.PATS = [r"(?!)"]
def conv(t):
    out = []; pos = 0; cnt = 0
    for m in L.DECL.finditer(t):
        if m.start() < pos: continue
        i, tt = L.depth_scan(t, m.end(), [" :=", ":=", " where", "\n\n"])
        if tt is None or tt in (" where", "\n\n"): continue
        j, t2 = L.depth_scan(t, m.end(), [" : ", " :\n"])
        out.append(t[pos:m.start()])
        if j != -1 and j < i:
            hdr = t[m.start():j + len(t2)].rstrip()
            ty = t[j + len(t2):i]
            ind = "\n    "
            out.append(hdr + ind + ind.join(lets) + ind + ty.lstrip())
        else:
            out.append(t[m.start():i])
        rest = t[i:]
        mb = re.match(r"\s*:=\s*by\b", rest)
        if mb:
            out.append(rest[:mb.end()] + "\n  " + "\n  ".join(lets)); pos = i + mb.end()
        else:
            mb = re.match(r"\s*:=", rest)
            out.append(rest[:mb.end()] + "\n  " + "\n  ".join(lets) + "\n "); pos = i + mb.end()
        cnt += 1
    out.append(t[pos:])
    return "".join(out), cnt
tail, c = conv(tail)
open(f, "w").write(head + tail); print(f, c, "decls")
