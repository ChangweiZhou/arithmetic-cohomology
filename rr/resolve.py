import os, re, json, sys, subprocess, collections
ROOT='/home/user/falt'
cands=collections.defaultdict(list)
for dp,dn,fn in os.walk(ROOT):
    if '/.lake' in dp or '/.git' in dp: continue
    rel=os.path.relpath(dp,ROOT)
    if rel.startswith('RequestProject'): continue
    for f in fn:
        if f.endswith('.lean'):
            cands[f[:-5]].append(os.path.join(rel,f))
# preferred paths from json packets
pref=collections.defaultdict(list)
for dp,dn,fn in os.walk(os.path.join(ROOT,'verification')):
    for f in fn:
        if f.endswith('.json'):
            try: s=open(os.path.join(dp,f)).read()
            except: continue
            for m in re.finditer(r'"module":\s*"([A-Za-z0-9_.]+)"[^{}]*?"path":\s*"([^"]+\.lean)"',s,re.S):
                pref[m.group(1)].append((dp,m.group(2)))
def key(p):  # latest snapshot by dir name date
    m=re.search(r'2026(\d{4})(T\d+)?',p); return (m.group(0) if m else '0', p)
def choose(mod):
    c=cands.get(mod,[])
    if not c: return None
    if len(set(open(os.path.join(ROOT,x),'rb').read() for x in c))==1: return c[0]
    pp=[p for _,p in pref.get(mod,[]) if os.path.exists(os.path.join(ROOT,p))]
    if pp: return sorted(pp,key=key)[-1]
    return sorted(c,key=key)[-1]
def imports(path):
    out=[]
    for line in open(os.path.join(ROOT,path)):
        m=re.match(r'\s*import\s+(\S+)',line)
        if m: out.append(m.group(1))
    return out
targets=sys.argv[1:]
seen={}; stack=list(targets); missing=set(); amb=[]
while stack:
    m=stack.pop()
    if m in seen: continue
    if m.startswith(('Mathlib','RequestProject','Lean','Std','Batteries','Aesop','Qq')) or m=='Lean': seen[m]=None; continue
    p=choose(m)
    seen[m]=p
    if p is None: missing.add(m); continue
    if len(set(open(os.path.join(ROOT,x),'rb').read() for x in cands[m]))>1: amb.append(m)
    stack+=imports(p)
local={k:v for k,v in seen.items() if v}
print('local modules',len(local),'missing',sorted(missing),'ambiguous',len(amb))
json.dump(local,open('/home/user/rrwork/closure.json','w'),indent=0)
rp=set()
for k,v in local.items():
    for i in imports(v):
        if i.startswith('RequestProject'): rp.add(i)
print('RequestProject imports',len(rp))
json.dump(sorted(rp),open('/home/user/rrwork/rp_imports.json','w'))
