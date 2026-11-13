import re,os,functools,collections,sys
sys.setrecursionlimit(100000)
def imps(p): return [m.group(1) for l in open(p) for m in [re.match(r'\s*(?:public )?import\s+(\S+)',l)] if m]
def path(m):
    if m.startswith('RequestProject'): return m.replace('.','/')+'.lean'
    return 'rr/'+m+'.lean'
dre=re.compile(r'^(?:@\[[^\]]*\]\s*)?((?:private |protected |noncomputable |partial |unsafe )*)(def|theorem|lemma|abbrev|structure|class|inductive|opaque|instance) +([^\s(:{\[]+)')
def names(p):
    stack=[];out=set()
    for l in open(p).read().split('\n'):
        m=re.match(r'^namespace (\S+)',l)
        if m: stack.append(m.group(1).split('.')); continue
        if re.match(r'^section(?: \S+)?\s*$',l): stack.append([]); continue
        if re.match(r'^end(?: \S+)?\s*$',l):
            if stack: stack.pop()
            continue
        m=dre.match(l)
        if m and 'private' not in m.group(1):
            out.add('.'.join([x for v in stack for x in v]+[m.group(3)]))
    return out
lake=open('lakefile.toml').read()
roots=re.findall(r'"([A-Za-z0-9_.]+)"',lake.split('name = "FaltingsRR"')[1].split('roots = ')[1])
seen=set(); st=[path(r) for r in roots]
while st:
    p=st.pop()
    if p in seen or not os.path.exists(p): continue
    seen.add(p); st+=[path(m) for m in imps(p) if not m.startswith(('Mathlib','Lean','Std','Batteries','Aesop','Qq'))]
own=collections.defaultdict(set)
for f in seen:
    for n in names(f): own[n].add(f)
dup={n:v for n,v in own.items() if len(v)>1}
dupfiles=set(f for v in dup.values() for f in v)
@functools.lru_cache(None)
def clos(p):
    out={p}
    for m in imps(p):
        q=path(m)
        if os.path.exists(q) and q in seen: out|=clos(q)
    return frozenset(out)
conf=collections.defaultdict(set)
for f in seen:
    c=clos(f)
    if not (c & dupfiles): continue
    for n,v in dup.items():
        h=v & c
        if len(h)>1: conf[tuple(sorted(h))].add(n)
print('closure',len(seen),'conflicting groups',len(conf))
for k,v in sorted(conf.items(),key=lambda x:-len(x[1]))[:30]: print(len(v),k,sorted(v)[:2])
if '--apply' in sys.argv:
    sys.path.insert(0,'/home/user/rrwork')
    import dedupe_lib as D
    def light(f):
        return (0 if f.startswith('rr/') and 'Compatibility' in f else 1 if f.endswith('Core.lean') else 2, len(clos(f)))
    for files,ns in conf.items():
        ns=[n for n in ns if n!='is']
        if not ns: continue
        files=sorted(files,key=light); owner=files[0]
        for x in files[1:]:
            if x in clos(owner): print('CYCLE skip',x,owner); continue
            lines,items=D.parse(x)
            drop=set()
            for full,a,b,t in items:
                if full in ns: drop.update(range(a,b))
            new=[l for i,l in enumerate(lines) if i not in drop]
            mod=owner[3:-5] if owner.startswith('rr/') else owner[:-5].replace('/','.')
            idx=max(i for i,l in enumerate(new[:80]) if re.match(r'\s*(public )?import ',l))
            pub='public ' if new[idx].startswith('public') else ''
            if not any(re.match(r'\s*(public )?import '+re.escape(mod)+r'\s*$',l) for l in new): new.insert(idx+1,pub+'import '+mod)
            open(x,'w').write('\n'.join(new)); print('edited',x,'owner',owner,len(drop),'lines')

