# Universal A_k conditions for f(u,w)=a w^2 + cubic + quartic (2-jet = a w^2): coefficients of psi(u)=f(u,w(u)), f_w(u,w(u))=0
import sympy as sp, pickle
u,w=sp.symbols('u w'); a=sp.symbols('a')
b=dict(((i,j),sp.Symbol(f'b{i}{j}')) for i in range(5) for j in range(5) if 3<=i+j<=4)
f=a*w**2+sum(b[k]*u**k[0]*w**k[1] for k in b)
# solve f_w=0 for w as power series in u up to u^6
N=7; cs=sp.symbols('w2:%d'%(N+1)); W=sum(cs[i-2]*u**i for i in range(2,N+1))
eq=sp.expand(sp.diff(f,w).subs(w,W)); sol={}
for i in range(2,N+1):
    co=sp.expand(eq).coeff(u,i).subs(sol)
    sol[cs[i-2]]=sp.solve(co,cs[i-2])[0]
Ws=W.subs(sol)
psi=sp.expand(sp.series(f.subs(w,Ws),u,0,8).removeO())
conds=[sp.factor(sp.together(psi.coeff(u,k))) for k in range(3,7)]
for k,c in zip(range(3,7),conds): print(f"u^{k}:",sp.count_ops(c),"ops")
pickle.dump((b,conds),open('ak.pkl','wb'))
