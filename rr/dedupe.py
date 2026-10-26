import re,os,glob,collections,json,sys
ROOTS=json.load(open('/home/user/rrwork/roots.json')) if os.path.exists('/home/user/rrwork/roots.json') else None
def imps(p):
    return [m.group(1) for l in open(p) for m in [re.match(r'\s*(?:public )?import\s+(\S+)',l)] if m]
def path(m):
    p=m.replace('.','/')+'.lean'
    if '/' in p and os.path.exists(p): return p
    q='rr/'+m+'.lean'
    return q if os.path.exists(q) else None
lake=open('lakefile.toml').read()
roots=re.findall(r'"([A-Za-z0-9_.]+)"',lake.split('name = "FaltingsRR"')[1])
roots=[r for r in roots if path(r)]
clos=set(); st=list(roots)
while st:
    m=st.pop(); p=path(m)
    if not p or p in clos: continue
    clos.add(p); st+=imps(p)
TOP=re.compile(r'^(?:@\[|/--|(?:private |protected |noncomputable |partial |unsafe )*(?:def|theorem|lemma|abbrev|instance|structure|class|inductive|opaque|example)\b|section\b|namespace\b|end\b|variable\b|open\b|#|attribute\b|set_option\b|local\b|include\b|omit\b|universe\b|/-)',re.M)
dre=re.compile(r'^(?:@\[[^\]]*\]\s*)?((?:private |protected |noncomputable |partial |unsafe )*)(def|theorem|lemma|abbrev|structure|class|inductive|opaque|instance) +([^\s(:{\[]+)')
def parse(p):
    lines=open(p).read().split('\n'); ns=[]; items=[]; i=0
    while i<len(lines):
        l=lines[i]
        m=re.match(r'^namespace (\S+)',l)
        if m: ns+=m.group(1).split('.'); i+=1; continue
        m=re.match(r'^end (\S+)',l)
        if m:
            k=len(m.group(1).split('.'))
            if ns[-k:]==m.group(1).split('.'): ns=ns[:-k]
            i+=1; continue
        # doc comment start
        start=i
        j=i
        if l.startswith('/--'):
            while j<len(lines) and '-/' not in lines[j]: j+=1
            j+=1
        while j<len(lines) and lines[j].startswith('@[') and not dre.match(lines[j]): j+=1
        if j<len(lines):
            m=dre.match(lines[j])
            if m and 'private' not in m.group(1):
                k=j+1
                while k<len(lines) and not (lines[k] and not lines[k][0].isspace() and TOP.match(lines[k])): k+=1
                full='.'.join(ns+[m.group(3)])
                items.append((full,start,k,'\n'.join(lines[j:k]).strip()))
                i=k; continue
        i+=1
    return lines,items
own=collections.defaultdict(list); parsed={}
for p in clos:
    lines,items=parse(p); parsed[p]=(lines,items)
    for full,a,b,t in items: own[full].append((p,a,b,t))
tc={}
def trans(p):
    if p in tc: return tc[p]
    tc[p]=set()
    out=set()
    for m in imps(p):
        q=path(m)
        if q: out.add(q); out|=trans(q)
    tc[p]=out; return out
plan=collections.defaultdict(list); diff=collections.defaultdict(list)
for full,v in own.items():
    if len(v)<2: continue
    cores=[x for x in v if x[0].endswith('Core.lean') or x[0].startswith('rr/') is False and 'Core' in x[0]]
    up=[x for x in v if all(x[0]==y[0] or x[0] in trans(y[0]) or y[0] not in trans(x[0]) for y in v)]
    up=[x for x in v if not any(y[0] in trans(x[0]) for y in v if y is not x)]
    keep=sorted(up or v,key=lambda x:(not x[0].endswith('Core.lean'),len(x[3])))[0]
    if any(keep[0] in trans(x[0]) for x in v if x is not keep) is False and len(up)>1: pass
    for x in v:
        if x is keep: continue
        sig=lambda t: re.sub(r'\s+',' ',re.split(r':=| where\b',t,1)[0]).strip()
        isthm=re.match(r'(?:@\[[^\]]*\]\s*)?(?:protected |noncomputable )*(theorem|lemma|instance)\b',x[3])
        if x[3]==keep[3] or sig(x[3])==sig(keep[3]) or (isthm and keep[0] in trans(x[0])): plan[x[0]].append((x[1],x[2],keep[0],full))
        else: diff[(x[0],keep[0])].append(full)
print('files to edit',len(plan),'decls',sum(len(v) for v in plan.values()))
print('differing groups',len(diff))
for k,v in list(diff.items())[:40]: print(' DIFF',k,len(v),v[:3])
if '--apply' in sys.argv:
    for p,rem in plan.items():
        lines=parsed[p][0]; drop=set(); owners=set()
        for a,b,o,f in rem: drop.update(range(a,b)); owners.add(o)
        new=[l for i,l in enumerate(lines) if i not in drop]
        mods=[('rr' and o[3:-5]) if o.startswith('rr/') else o[:-5].replace('/','.') for o in owners]
        # insert imports after last import line
        idx=max(i for i,l in enumerate(new[:80]) if re.match(r'\s*(public )?import ',l))
        pub='public ' if new[idx].startswith('public') else ''
        add=[pub+'import '+m for m in sorted(mods) if not any(re.match(r'\s*(public )?import '+re.escape(m)+r'\s*$',l) for l in new)]
        new[idx+1:idx+1]=add
        open(p,'w').write('\n'.join(new))
    print('applied')
