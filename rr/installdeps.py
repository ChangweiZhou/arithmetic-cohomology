"""Install missing rr/ imports of the given rr modules from the newest checked copy under verification/."""
import os,re,glob,json,sys
def exists(m):
    if m.startswith(('Mathlib','Lean','Std','Batteries','Aesop','Qq')): return True
    if m.startswith('RequestProject'): return os.path.exists(m.replace('.','/')+'.lean')
    return os.path.exists('rr/'+m+'.lean')
def candidates(m):
    out=[]
    for f in glob.glob('verification/**/'+m+'.lean',recursive=True):
        if '/audits/' in f: continue
        out.append(f)
    return sorted(out)
stack=list(sys.argv[1:]); seen=set()
while stack:
    m=stack.pop()
    if m in seen: continue
    seen.add(m)
    p='rr/'+m+'.lean' if not m.startswith('RequestProject') else m.replace('.','/')+'.lean'
    if not os.path.exists(p):
        c=candidates(m)
        print('MISSING',m,'->',c[-1] if c else None)
        if not c: continue
        os.system(f'cp {c[-1]} {p}')
    for line in open(p):
        mm=re.match(r'\s*(?:public\s+)?import\s+(\S+)',line)
        if mm and not exists(mm.group(1)): stack.append(mm.group(1))
