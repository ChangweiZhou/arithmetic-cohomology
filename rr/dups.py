import re,os,glob,collections,sys
files=glob.glob('RequestProject/**/*.lean',recursive=True)+glob.glob('rr/*.lean')
decl=re.compile(r'^(?:@\[[^\]]*\]\s*)?((?:private |protected |noncomputable |partial |unsafe )*)(def|theorem|lemma|abbrev|instance|structure|class|inductive|opaque) +([^\s(:{\[]+)',re.M)
def blocks(path):
    s=open(path).read()
    ns=[];out=[]
    for line_no,l in enumerate(s.split('\n')):
        m=re.match(r'^namespace (\S+)',l)
        if m: ns.append(m.group(1)); continue
        m=re.match(r'^end (\S+)',l)
        if m and ns and ns[-1]==m.group(1): ns.pop(); continue
        m=decl.match(l)
        if m and 'private' not in m.group(1) and m.group(2)!='instance':
            name=m.group(3)
            full='.'.join(ns+[name]) if not name.startswith('_root_') else name[7:]
            out.append(full)
    return out
own=collections.defaultdict(list)
for f in files:
    try:
        for d in set(blocks(f)): own[d].append(f)
    except Exception as e: pass
d={k:v for k,v in own.items() if len(v)>1}
pairs=collections.Counter(tuple(sorted(v)) for v in d.values())
print(len(d),'duplicated names in',len(pairs),'file groups')
for k,c in pairs.most_common(60): print(c,k)
