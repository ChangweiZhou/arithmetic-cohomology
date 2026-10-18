import sympy as sp, pickle
X,Y,Z,s=sp.symbols('X Y Z s'); u,w=sp.symbols('u w')
F,q,g1,g2=pickle.load(open('fam2.pkl','rb'))
al,be,ga,ep,ze,c1,c2,c3,d1,d2,d3=sp.symbols('alpha beta gamma epsilon zeta c1 c2 c3 d1 d2 d3')
s1,m=sp.symbols('s1 m')
b,conds=pickle.load(open('ak.pkl','rb'))
Fn=F.subs({al:1,be:1,ga:1})
f=sp.expand(Fn.subs({Z:1,X:u,Y:w+m*u,s:s1}))
P=sp.Poly(f,u,w)
lin=[P.coeff_monomial(1),P.coeff_monomial(u),P.coeff_monomial(w),P.coeff_monomial(u**2),P.coeff_monomial(u*w)]
M=sp.Matrix([[sp.diff(e,t) for t in (c1,c2,c3,d1,d2,d3)] for e in lin])
print("rank of linear system:",M.rank())
sol=sp.solve(lin,[c1,c2,c3,d1,d2,d3],dict=True)
print("solutions:",len(sol)," free vars:",[t for t in (c1,c2,c3,d1,d2,d3) if t not in sol[0]] if sol else None)
S=sol[0]; fs=sp.Poly(sp.expand(f.subs(S)),u,w)
sub={sp.Symbol('a'):fs.coeff_monomial(w**2)}
for (i,j),bij in b.items(): sub[bij]=fs.coeff_monomial(u**i*w**j)
eqs=[sp.numer(sp.together(c.subs(sub))) for c in conds]
for k,e in zip(range(3,7),eqs): print(f"A{k} eq: vars",sorted(map(str,e.free_symbols))," deg",sp.Poly(e).total_degree())
pickle.dump((S,eqs,sub),open('a6eqs.pkl','wb'))
