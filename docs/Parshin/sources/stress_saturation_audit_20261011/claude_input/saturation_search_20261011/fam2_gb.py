import sympy as sp, pickle, random, sys
X,Y,Z,s=sp.symbols('X Y Z s')
F,q,g1,g2=pickle.load(open('fam2.pkl','rb'))
syms=sp.symbols('alpha beta gamma epsilon zeta c1 c2 c3 d1 d2 d3')
def sing_members(Fn):
    out=set()
    for ch in ({Z:1},{Y:1},{X:1}):
        f=sp.expand(Fn.subs(ch)); a,b=[v for v in (X,Y,Z) if v not in ch]
        G=sp.groebner([f,sp.diff(f,a),sp.diff(f,b)],a,b,s,order='lex')
        el=[g for g in G.exprs if not (g.has(a) or g.has(b))]
        for e in el: out.add(sp.factor(e))
    return out
if __name__=="__main__":
    random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 3)
    vals={v:sp.Integer(random.choice([-3,-2,-1,1,2,3])) for v in syms}
    Fn=sp.expand(F.subs(vals))
    for e in sing_members(Fn): print(e)
