import re,os,glob,functools,sys
def imps(p): return [m.group(1) for l in open(p) for m in [re.match(r'\s*(?:public )?import\s+(\S+)',l)] if m]
def path(m): return m.replace('.','/')+'.lean' if m.startswith('RequestProject') else 'rr/'+m+'.lean'
@functools.lru_cache(None)
def clos(p):
    out=set()
    for m in imps(p):
        q=path(m)
        if os.path.exists(q): out.add(q); out|=clos(q)
    return frozenset(out)
R=re.compile(r'^(?:noncomputable )?instance (?![\w\']+ *[:(\[{])[^\n]*(?:\n[ ]{2,}[^\n]*)*',re.M)
def blocks(f): return [m.group(0) for m in R.finditer(open(f).read())]
files=glob.glob('RequestProject/**/*.lean',recursive=True)+glob.glob('rr/*.lean')
B={f:blocks(f) for f in files}
hits={}
for f in files:
    for g in clos(f):
        for b in B.get(f,[]):
            if b in B.get(g,[]): hits.setdefault(f,set()).add(b)
for f,bs in hits.items(): print(f,len(bs),[b.split('\n')[0][:80] for b in bs][:2])
if '--apply' in sys.argv:
    for f,bs in hits.items():
        s=open(f).read()
        for b in bs: s=s.replace(b+'\n','',1)
        open(f,'w').write(s)
    print('applied')
