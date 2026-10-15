import sympy as s,json,time,sys
u=int(sys.argv[1]);v=int(sys.argv[2]);typ=int(sys.argv[3])
X=v*v;Y=u*u
polys={2:13783175*X**2-79509600*X*Y-4368681216*Y**2,
3:1649*X**3+73024*X**2*Y-5136048*X*Y**2+60466176*Y**3,
4:5035825*X**4-314015840*X**3*Y+7264941568*X**2*Y**2-73569669120*X*Y**3+279595597824*Y**4,
0:v**4-432*u**4}
N=polys[typ];print('N',typ,N,flush=True)
t=time.time();f=s.factorint(abs(N),limit=500000);print('FACTOR',f,'seconds',time.time()-t,flush=True)
out={'u':u,'v':v,'index':typ,'value':str(N),'factors':{str(p):int(e) for p,e in f.items()},'probable_primes':{str(p):bool(s.isprime(p)) for p in f},'seconds':time.time()-t}
open('/mnt/data/field_account_20261014/factor_%s_%s_%s.json'%(u,v,typ),'w').write(json.dumps(out,indent=2))
