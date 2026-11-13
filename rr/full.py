import json,os,re,shutil,collections,sys
ROOT='.'
idx=collections.defaultdict(list)
for dp,dn,fn in os.walk('verification'):
    for f in fn:
        if f.endswith('.lean'): idx[f[:-5]].append(os.path.join(dp,f))
for f in os.listdir('.'):
    if f.endswith('.lean'): idx[f[:-5]].append(f)
git_root=set(f[:-5] for f in os.popen('git ls-files "*.lean"').read().split() if '/' not in f)
pref=collections.defaultdict(list)
for dp,dn,fn in os.walk('verification'):
    for f in fn:
        if f.endswith('.json'):
            try: s=open(os.path.join(dp,f)).read()
            except: continue
            for m in re.finditer(r'"module":\s*"([A-Za-z0-9_.]+)"[^{}]*?"path":\s*"([^"]+\.lean)"',s,re.S):
                if os.path.exists(m.group(2)): pref[m.group(1)].append(m.group(2))
def key(p):
    m=re.search(r'2026(\d{4})(T\d+)?',p); return (m.group(0) if m else '0', p)
def choose(mod, rel=None):
    c=idx.get(mod.split('.')[-1],[])
    if rel: c=[x for x in c if x.endswith(rel)] or c
    if not c: return None
    pp=[p for p in pref.get(mod,[]) if p in c]
    return sorted(pp or c,key=key)[-1]
def imps(p):
    return [m.group(1) for l in open(p) for m in [re.match(r'\s*import\s+(\S+)',l)] if m]
ext=('Mathlib','Lean','Std','Batteries','Aesop','Qq','Plausible','ProofWidgets','ImportGraph','LeanSearchClient')
st=sys.argv[1:]; seen=set(); math=set(); unres=[]; amb=0
while st:
    m=st.pop()
    if m in seen: continue
    seen.add(m)
    if m.startswith(ext) or m=='Lean': 
        if m.startswith('Mathlib'): math.add(m)
        continue
    if m.startswith('RequestProject'):
        p=m.replace('.','/')+'.lean'
        if not os.path.exists(p):
            s=choose(m,p)
            if not s: unres.append(m); continue
            os.makedirs(os.path.dirname(p),exist_ok=True); shutil.copy(s,p)
    else:
        p='rr/'+m+'.lean'
        if not os.path.exists(p):
            s=choose(m)
            if not s: unres.append(m); continue
            shutil.copy(s,p)
    st+=imps(p)
print('modules',len(seen)-len(math),'unresolved',unres)
open('/home/user/rrwork/mathlib_targets.txt','w').write('\n'.join(sorted(math)))
json.dump(sorted(x for x in seen if not x.startswith(ext)),open('/home/user/rrwork/all.json','w'))
