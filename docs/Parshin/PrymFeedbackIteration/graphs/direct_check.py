from cover_defect import *

def explicit(n,e,q):
    c=cover_data(n,e,q);G=range(c['d']);verts=[];qout=[]
    for v,H in enumerate(c['sv']):
        reps=sorted({min(g^h for h in H)for g in G})
        for x in reps:verts.append((v,x));qout.append(c['local_genera'][v])
    idx={vx:i for i,vx in enumerate(verts)};lift=[]
    for j,(v,w,l)in enumerate(e):
        a=c['a'][j];b=c['vol'][j];I={0,a}
        reps=sorted({min(g^x for x in I)for g in G})
        for g in reps:
            va=(v,min(g^h for h in c['sv'][v]));wb=(w,min(g^b^h for h in c['sv'][w]))
            lift.append((idx[va],idx[wb],S.Rational(l,2 if a else 1)))
    return len(verts),lift,qout

cases=[('K4',4,[(0,1,1),(0,2,1),(0,3,1),(1,2,1),(1,3,1),(2,3,1)],[0]*4),('banana4',2,[(0,1,1)]*4,[0,0]),('K4-varied',4,[(0,1,1),(0,2,2),(0,3,3),(1,2,5),(1,3,7),(2,3,11)],[0]*4)]
for name,n,e,q in cases:
    v,ee,qq=explicit(n,e,q);print('START',name,v,len(ee),flush=True)
    direct=invariants(v,ee,qq);four=evaluate(n,e,q)
    for k in('delta','tau','theta','epsilon'):assert S.factor(direct[k]-four['cover'][k])==0,(name,k,direct[k],four['cover'][k])
    print('PASSED',name,{k:str(direct[k])for k in('delta','tau','theta','epsilon')},'T',str(four['T']),flush=True)
