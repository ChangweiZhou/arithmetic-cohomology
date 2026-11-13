"""Print an import path from the first module to the second (rr/ + RequestProject)."""
import os,re,sys,collections
def path_of(m):
    return m.replace('.','/')+'.lean' if m.startswith('RequestProject') else 'rr/'+m+'.lean'
def imports(m):
    p=path_of(m)
    if not os.path.exists(p): return []
    return [x for x in re.findall(r'^\s*(?:public\s+)?import\s+(\S+)',open(p).read(),re.M)
            if not x.startswith(('Mathlib','Lean','Std','Batteries','Aesop','Qq'))]
src,dst=sys.argv[1],sys.argv[2]
prev={src:None}; dq=collections.deque([src])
while dq:
    m=dq.popleft()
    if m==dst: break
    for i in imports(m):
        if i not in prev: prev[i]=m; dq.append(i)
if dst not in prev: print('no path'); sys.exit()
p=[dst]
while prev[p[-1]]: p.append(prev[p[-1]])
print(' <- '.join(p))
