import sympy as sp, pickle
X,Y,Z,s=sp.symbols('X Y Z s'); x,y=sp.symbols('x y')
F,q,g1,g2=pickle.load(open('fam2.pkl','rb'))
al,be,ga,ep,ze,c1,c2,c3,d1,d2,d3=sp.symbols('alpha beta gamma epsilon zeta c1 c2 c3 d1 d2 d3')
s1=sp.symbols('s1')
f=sp.expand(F.subs({Z:1,X:x,Y:y,s:s1}))
lin=[f.subs({x:0,y:0})]+[sp.diff(f,v).subs({x:0,y:0}) for v in (x,y)]+[sp.diff(f,a,b).subs({x:0,y:0}) for a,b in ((x,x),(x,y),(y,y))]
M=sp.Matrix([[sp.diff(e,u) for u in (c1,c2,c3,d1,d2,d3)] for e in lin])
print("rank of linear E6 system in (c,d):",M.rank(), " det:",sp.factor(M.det()))
S=sp.solve(lin,[c1,c2,c3,d1,d2,d3],dict=True)[0]
fE=sp.expand(f.subs(S))
P3=sp.Poly(sum(t for t in sp.Add.make_args(fE) if sp.Poly(t,x,y).total_degree()==3),x,y)
P4=sp.Poly(sum(t for t in sp.Add.make_args(fE) if sp.Poly(t,x,y).total_degree()==4),x,y)
a3,a2,a1,a0=[sp.factor(sp.together(P3.coeff_monomial(m))) for m in (x**3,x**2*y,x*y**2,y**3)]
print("cubic part coefficients:",a3,"|",a2,"|",a1,"|",a0)
