#!/usr/bin/env python3
import sys, re, collections
raw = open(sys.argv[1], encoding='utf-8', errors='replace').read().splitlines()
pats = ["no-two-face","no two face","two-face","zero-sum","zero sum","subset-face","subset face",
        "descendant","thickness outlet","outlet","primitive petri","jet estimate","remaining-gaps",
        "remaining gaps","stable-frame","finite-place","common-divisor"]
by = {p: collections.defaultdict(set) for p in pats}
for ln in raw:
    m = re.match(r'^(origin/[^:]+):([^:]+):(\d+):(.*)$', ln)
    if not m: continue
    br, path, no, txt = m.groups()
    low = txt.lower()
    for p in pats:
        if p in low:
            by[p][(path, int(no), txt.strip()[:220])].add(br.replace('origin/',''))
for p in pats:
    d = by[p]
    paths = collections.Counter(k[0] for k in d)
    brs = set().union(*d.values()) if d else set()
    print(f"=== '{p}': {len(d)} unique (path,line,text); {len(paths)} files; {len(brs)} branches")
    for path, n in sorted(paths.items()):
        print(f"     {n:4d}  {path}")
