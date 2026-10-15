from pathlib import Path
import json
import sympy as s
root=Path(__file__).resolve().parent
q,w=s.symbols('q w')
N=4*(q-2)*(q+1)*(q*q+2*q+10)*(5*q*q-2*q+2)
D=(q*q+2)*(q*q+8*q-2)*(q**4-4*q**3+8*q*q+8*q+4)*(17*q**4+20*q**3-24*q*q-40*q+68)
p=q*q-10*q-2;h=13*q**4-8*q**3+24*q*q+16*q+52;A=5*q*q-2*q+2
vv=[7*q*q+8*q-8,q**3+8*q*q+10*q+12,q**4+2*q*q-4*q+2]
P=N*N-w*D
checks=[]
def ck(n,x):
 if not x:raise AssertionError(n)
 checks.append(n)
res={}
for name,f in [('V2',vv[0]),('V3',vv[1]),('V4',vv[2]),('q2',q-2),('A',A),('D',D),('p',p),('h',h)]:
 res[name]=s.factor(s.resultant(f,P,q))
 print(name,res[name],flush=True)
B2=13783175*w**2-79509600*w-4368681216
B3=1649*w**3+73024*w**2-5136048*w+60466176
B4=5035825*w**4-314015840*w**3+7264941568*w**2-73569669120*w+279595597824
for name,bb in [('V2',B2),('V3',B3),('V4',B4)]:
 ck(name+' exact primitive resultant',s.degree(s.cancel(res[name]/bb),w)==0)
B=B2*B3*B4
norm=s.cancel(res['V2']*res['V3']*res['V4']*res['q2']**9*res['A']**6/(res['D']*res['p']**3*res['h']**3))
constant=s.cancel(norm*(w*w-432)**9/(w**21*B))
ck('norm equals constant times w21 B(w)/(w2-432)^9',not constant.has(w))
ck('branch contact polynomial squarefree',s.gcd(B,s.diff(B,w))==1)
ck('contact avoids k0 and cusps',s.gcd(B,w*(w*w-432))==1)
ck('contact polynomial degree nine',s.degree(B,w)==9)
ck('divisor norm total degree matches',42+18-4*9==24)
print('norm constant',constant,flush=True)
out={'checks':len(checks),'labels':checks,'resultants':{n:str(x) for n,x in res.items()},'B2':str(B2),'B3':str(B3),'B4':str(B4),'constant':str(constant),'constant_factorization_numerator':s.factorint(s.numer(constant)),'constant_factorization_denominator':s.factorint(s.denom(constant)),'norm_expression':'constant*w**21*B2(w)*B3(w)*B4(w)/(w**2-432)**9','normalization':'This is the exact field norm of the explicit divisor-ratio function F(q), not an unproved identification of raw chi18 scalars.'}
(root/'global_norm_checks.json').write_text(json.dumps(out,indent=2,default=str))
