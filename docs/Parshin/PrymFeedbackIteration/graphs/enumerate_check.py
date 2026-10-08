from cover_defect import *

def compositions(total,slots):
    if slots==1:yield(total,);return
    for k in range(total+1):
        for tail in compositions(total-k,slots-1):yield(k,)+tail

def all_graphs():
    seen=set();out=[]
    for n in range(1,5):
        slots=[(v,w)for v in range(n)for w in range(v,n)]
        for m in range(max(1,n-1),n+3):
            b=m-n+1
            if b>3:continue
            for counts in compositions(m,len(slots)):
                e=[(v,w,1)for j,(v,w)in enumerate(slots)for _ in range(counts[j])]
                seenV={0}
                while True:
                    new=seenV|{z for v,w,l in e if v in seenV or w in seenV for z in(v,w)}
                    if new==seenV:break
                    seenV=new
                if len(seenV)!=n:continue
                deg=[sum(z==v for x,y,l in e for z in(x,y))for v in range(n)]
                for q in compositions(3-b,n):
                    if any(deg[v]-2+2*q[v]<=0 for v in range(n)):continue
                    labels=[]
                    for p in itertools.permutations(range(n)):
                        qq=tuple(q[p[v]]for v in range(n))
                        cc=tuple(counts[slots.index(tuple(sorted((p[v],p[w]))))]for v,w in slots)
                        labels.append((qq,cc))
                    key=(n,min(labels))
                    if key in seen:continue
                    seen.add(key);out.append((n,e,q))
    return out

if __name__=='__main__':
    graphs=all_graphs();print('COUNT',len(graphs),flush=True)
    worst=(-1e9,None);results=[]
    rnd=random.Random(107)
    for j,(n,e,q)in enumerate(graphs):
        values=[]
        for trial in range(9):
            lengths=([1]*len(e)if trial==0 else [S.Rational(10)**rnd.randint(-3,3)for _ in e])
            ee=[(v,w,l)for (v,w,_),l in zip(e,lengths)]
            v=evaluate(n,ee,q);t=v['T'];ratio=S.factor(t/sum(S.Rational(l)for l in lengths))
            values.append(str(ratio))
            if float(ratio)>worst[0]:worst=(float(ratio),(j,n,e,q,lengths,str(ratio)))
            assert t<0,(j,ee,q,t)
        results.append(dict(id=j,vertices=n,edges=e,q=q,ratios=values))
        print('DONE',j,'n',n,'m',len(e),'q',q,'worst',worst,flush=True)
    Path=__import__('pathlib').Path
    Path(__file__).with_name('all-strata-exact.json').write_text(json.dumps(dict(count=len(graphs),checks=len(graphs)*9,worst=worst,results=results),indent=2,default=str))
