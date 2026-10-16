#!/usr/bin/env python3
"""Independent exact reconstruction of the pasted finite mod-2 model.
Does not identify it with the actual family, or compute a BMY score.
"""
from pathlib import Path
import itertools,json,hashlib
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'docs/Parshin/sources/switch_line_thickness_20261016/MODEL.json'
Jpairs=[(0,4),(1,5),(2,3)]
def pair(x,y):return sum(((x>>i&1)*(y>>j&1)+(x>>j&1)*(y>>i&1)) for i,j in Jpairs)%2
ID=tuple(1<<j for j in range(6))
def act(m,x):
 z=0
 for j in range(6):
  if x>>j&1:z^=m[j]
 return z
def comp(a,b):return tuple(act(a,x) for x in b)
def power(a,n):
 r=ID
 for _ in range(n):r=comp(r,a)
 return r

def inverse(m):return tuple(next(x for x in range(64) if act(m,x)==e) for e in ID)
def span(b):
 out={0}
 for v in b:out|={x^v for x in list(out)}
 return tuple(sorted(out))
def symplectic(m):return all(pair(act(m,x),act(m,y))==pair(x,y) for x,y in itertools.product(ID,repeat=2))
def subgroup(gens):
 out={ID};todo=[ID]
 while todo:
  a=todo.pop()
  for g in gens:
   b=comp(a,g)
   if b not in out:out.add(b);todo.append(b)
 return sorted(out)
rot=[]
for a,b in itertools.product(range(4),repeat=2):
 v=4|a;w=8|b
 m=tuple(x^(v if pair(x,w)^pair(x,v) else 0)^(w if pair(x,w) else 0) for x in ID)
 for n in [m,power(m,2)]:
  assert symplectic(n) and power(n,3)==ID and n!=ID and act(n,1)==1 and act(n,2)==2
  rot.append((n,span((v,w))))
rotLookup={m:j for j,(m,P) in enumerate(rot)}
lags=set()
for a,b,c in itertools.combinations(range(1,64),3):
 if pair(a,b) or pair(a,c) or pair(b,c) or c in span((a,b)):continue
 lags.add(span((a,b,c)))
lags=sorted(lags);lookup={L:j for j,L in enumerate(lags)};assert len(lags)==135
perms=[tuple(lookup[tuple(sorted(act(m,x) for x in L))] for L in lags) for m,P in rot]
split=[tuple(len(set(L)&set(P))==2 for L in lags) for m,P in rot]
s=(1,2,4,8,18,33);assert power(s,2)==ID and s!=ID
assert all(comp(s,m)==comp(m,s) for m,P in rot)
# The following explicit symplectic maps only produce conjugacy witnesses.
# Exhaustiveness of this auxiliary group is not needed for the certificate.
generators=[m for m,P in rot]+[(1,2,8,4,16,32),(1,2,4,8,17,32),(1,2,4,8,16,34),(2,1,4,8,32,16),(1,3,4,8,48,32)]
assert all(symplectic(m) for m in generators)
G=subgroup(generators)
def conj(m,g):return rotLookup[comp(comp(m,rot[g][0]),inverse(m))]
first=[next(m for m in G if conj(m,g)==0) for g in range(32)]
stab=[m for m in G if conj(m,0)==0]
normalized=[];configurations=[]
for a,b,c in itertools.product(range(32),repeat=3):
 invp=comp(comp(power(rot[c][0],2),power(rot[b][0],2)),power(rot[a][0],2))
 d=rotLookup.get(comp(invp,s))
 if d is not None:
  tup=(a,b,c,d);configurations.append(tup)
  if a==0:normalized.append(tup)
assert len(configurations)==11520 and len(normalized)==360
remaining=set(normalized);classes=[]
while remaining:
 rep=min(remaining);orb={tuple(conj(m,g) for g in rep) for m in stab}
 assert orb<=remaining;remaining-=orb;classes.append((rep,orb))
assert len(classes)==24
needed=list(dict.fromkeys([ID]+first))
selection={}
for tup in normalized:
 ri=next(j for j,(rep,orb) in enumerate(classes) if tup in orb);rep=classes[ri][0]
 m=next(m for m in stab if tuple(conj(m,g) for g in tup)==rep)
 if m not in needed:needed.append(m)
 selection[tup[1:3]]=(ri,needed.index(m))
assert all(symplectic(m) and comp(m,s)==comp(s,m) for m in needed)

def orbit_certificate(tup):
 label=[-1]*135;words=[None]*135;roots=[];orbits=[]
 for x in range(135):
  if label[x]>=0:continue
  j=len(roots);roots.append(x);label[x]=j;words[x]=[];todo=[x];orb=[]
  while todo:
   a=todo.pop(0);orb.append(a)
   for i,g in enumerate(tup):
    b=perms[g][a]
    if label[b]<0:label[b]=j;words[b]=words[a]+[i];todo.append(b)
  orbits.append(sorted(orb))
 counts=[len(o) for o in orbits];splits=[[sum(split[g][x] for x in o) for g in tup] for o in orbits]
 assert all(4*n>=len(o) for o,ns in zip(orbits,splits) for n in ns)
 return {'label':label,'roots':roots+[0]*(8-len(roots)),'words':words,'orbits':orbits,'counts':counts+[0]*(8-len(counts)),'splits':splits+[[0]*4]*(8-len(splits)), 'group_order':len(subgroup([rot[g][0] for g in tup]))}
cases=[{'generators':rep,**orbit_certificate(rep)} for rep,orb in classes]
# Exact orbit table frequencies, exhaustive in all 11,520 configurations.
patterns={}
for tup in configurations:
 normal=tuple(conj(first[tup[0]],g) for g in tup)
 ri,_=selection[normal[1:3]];case=cases[ri]
 table=tuple(sorted((case['counts'][j],*case['splits'][j]) for j in range(8) if case['counts'][j]))
 patterns[table]=patterns.get(table,0)+1
assert sorted(patterns.values())==[1152,10368]
wrong=(0,0,3,9)
assert comp(comp(comp(rot[wrong[0]][0],rot[wrong[1]][0]),rot[wrong[2]][0]),rot[wrong[3]][0])==ID
blind=[x for x in range(135) if all(not split[g][x] for g in wrong)]
assert len(blind)==54 and all(perms[g][x] in blind for g in wrong for x in blind)
# Store a canonical basis for each concrete 8-point subspace.
bases=[next((a,b,c) for a,b,c in itertools.combinations(L[1:],3) if span((a,b,c))==L) for L in lags]
model={'basis':['e1','e2','e3','f3','f1','f2'],'infinity':s,'rotations':[{'matrix':m,'plane':P,'points':[act(m,x) for x in range(64)],'lagrangians':pm,'split':sp} for (m,P),pm,sp in zip(rot,perms,split)],
 'lagrangians':lags,'lagrangian_bases':bases,'normalizers':[{'matrix':m,'inverse':inverse(m),'points':[act(m,x) for x in range(64)],'inverse_points':[act(inverse(m),x) for x in range(64)],'lagrangians':[lookup[tuple(sorted(act(m,x) for x in L))] for L in lags], 'inverse_lagrangians':[lookup[tuple(sorted(act(inverse(m),x) for x in L))] for L in lags],'conjugates':[conj(m,g) for g in range(32)]} for m in needed],
 'first_normalizer':[needed.index(m) for m in first], 'normalized_selector':[[selection.get((b,c),(0,0)) for c in range(32)] for b in range(32)],'cases':cases,'wrong_generators':wrong,'wrong_blind':blind,'counts':{'configurations':len(configurations),'normalized':360,'cases':24,'normalizers':len(needed),'lagrangians':135},'patterns':[{'frequency':n,'table':tab} for tab,n in sorted(patterns.items())],
 'scope':'Explicit symplectic binary model with alternating rank-two infinity shear. Actual-family monodromy, stable-model and kernel-type realization are not derived. No depth-two scan or full BMY score.'}
OUT.write_text(json.dumps(model,indent=2)+'\n')
print(json.dumps({'counts':model['counts'],'orbit_table':model['patterns'],'representative_group_orders':sorted(set(c['group_order'] for c in cases)), 'wrong_relation_all_mixed':54,'sha256':hashlib.sha256(OUT.read_bytes()).hexdigest()},indent=2))
