import re,subprocess,collections
BASE='8a8b9b87'
dre=re.compile(r'^(?:@\[[^\]]*\]\s*)?((?:private |protected |noncomputable |partial |unsafe )*)(def|theorem|lemma|abbrev|structure|class|inductive|opaque|instance) +([^\s(:{\[]+)')
def names(text):
    stack=[];out={}
    for i,l in enumerate(text.split('\n')):
        m=re.match(r'^namespace (\S+)',l)
        if m: stack.append(('ns',m.group(1).split('.'))); continue
        m=re.match(r'^section(?: (\S+))?\s*$',l)
        if m: stack.append(('sec',[])); continue
        m=re.match(r'^end(?: (\S+))?\s*$',l)
        if m:
            if stack: stack.pop()
            continue
        m=dre.match(l)
        if m and 'private' not in m.group(1):
            ns=[x for k,v in stack for x in v]
            out[i]='.'.join(ns+[m.group(3)])
    return out
files=subprocess.check_output(['git','diff','--name-only',BASE,'HEAD','--','RequestProject','rr']).decode().split()
removed=collections.defaultdict(list)
import difflib
for f in files:
    if not f.endswith('.lean'): continue
    try: old=subprocess.check_output(['git','show',BASE+':'+f],stderr=subprocess.DEVNULL).decode()
    except: continue
    new=open(f).read()
    on=names(old); nn=set(names(new).values())
    ol=old.split('\n')
    for i,n in on.items():
        if n not in nn: removed[f].append(n)
# all names declared anywhere now
import glob
allnow=collections.defaultdict(set)
for g in glob.glob('RequestProject/**/*.lean',recursive=True)+glob.glob('rr/*.lean'):
    for n in names(open(g).read()).values(): allnow[n].add(g)
bad=[(f,n) for f,ns in removed.items() for n in ns if n not in allnow]
print('removed',sum(len(v) for v in removed.values()),'with no remaining owner',len(bad))
for b in bad[:40]: print(b)
