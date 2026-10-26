import re,os,glob
def strip(s): return re.sub(r'/-.*?-/','',s,flags=re.S)
def ismod(p):
    for l in strip(open(p).read()).split('\n'):
        if l.strip()=='' or l.strip().startswith('--'): continue
        return l.strip()=='module'
    return False
def path(m):
    if m.startswith('RequestProject'): return m.replace('.','/')+'.lean'
    return 'rr/'+m+'.lean'
def convert(p):
    L=open(p).read().split('\n')
    idx=[i for i,l in enumerate(L) if re.match(r'^import\s',l)]
    for i in idx: L[i]='public '+L[i]
    last=max(idx) if idx else -1
    L.insert(last+1,'\n@[expose] public section')
    L.insert(0,'module\n')
    open(p,'w').write('\n'.join(L))
done=set()
while True:
    todo=set()
    for f in glob.glob('RequestProject/**/*.lean',recursive=True)+glob.glob('rr/*.lean'):
        if not ismod(f): continue
        for l in open(f):
            m=re.match(r'\s*(?:public )?import\s+(\S+)',l)
            if m and not m.group(1).startswith(('Mathlib','Lean','Std','Batteries','Aesop','Qq')):
                q=path(m.group(1))
                if os.path.exists(q) and not ismod(q): todo.add(q)
    if not todo: break
    for q in todo: convert(q); done.add(q); print('converted',q)
print(len(done))
