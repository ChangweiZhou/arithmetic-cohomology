from pathlib import Path
import sys,json
import sympy as s
from sympy.polys.domains import QQ_I
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'inputs/parshin_global_conjugacy_cycle_20261012'))
from gluing_formula import gluing_coefficients,reconstruction_scalar
q=s.symbols('q'); I=s.I
Q=QQ_I.poly_ring('q'); Qq=Q.gens[0]
data=list(json.loads((root/'inputs/parshin_bidirectional_20261012/gluing_variants.json').read_text()).values())[0]
polys=[7*q*q+8*q-8,q**3+8*q*q+10*q+12,q**4+2*q*q-4*q+2]
checks=[]; rows=[]
for ff in polys:
    mod=Q.from_sympy(ff)
    def red(x):return x%mod
    class R:
        def __init__(self,a=0): self.v=red(a.v if isinstance(a,R) else a if isinstance(a,type(Qq)) else Q.from_sympy(s.sympify(a)))
        @classmethod
        def frompoly(cls,a):obj=cls();obj.v=red(a);return obj
        def __add__(self,b):return R.frompoly(self.v+R(b).v)
        __radd__=__add__
        def __neg__(self):return R.frompoly(-self.v)
        def __sub__(self,b):return self+-R(b)
        def __rsub__(self,b):return R(b)+-self
        def __mul__(self,b):return R.frompoly(self.v*R(b).v)
        __rmul__=__mul__
        def __pow__(self,n):
            if n<0:return self.inv()**(-n)
            a=R(1);b=self
            while n:
                if n&1:a=a*b
                b=b*b;n//=2
            return a
        def inv(self):
            aa,bb,g=self.v.gcdex(mod)
            assert g.degree()==0
            return R.frompoly(aa/g.LC)
        def __truediv__(self,b):return self*R(b).inv()
        def __bool__(self):return bool(self.v)
        def expr(self):return Q.to_sympy(self.v)
    class J:
        def __init__(self,a=0,d=0):
            if isinstance(a,J):self.v,self.d=a.v,a.d
            else:self.v,self.d=R(a),R(d)
        def __add__(self,b):b=J(b);return J(self.v+b.v,self.d+b.d)
        __radd__=__add__
        def __neg__(self):return J(-self.v,-self.d)
        def __sub__(self,b):return self+-J(b)
        def __rsub__(self,b):return J(b)+-self
        def __mul__(self,b):b=J(b);return J(self.v*b.v,self.d*b.v+self.v*b.d)
        __rmul__=__mul__
        def __pow__(self,n):
            if n<0:return self.inv()**(-n)
            a=J(1);b=self
            while n:
                if n&1:a=a*b
                b=b*b;n//=2
            return a
        def inv(self):iv=self.v.inv();return J(iv,-self.d*iv*iv)
        def __truediv__(self,b):return self*J(b).inv()
    def evalrat(e):
        n,d=s.fraction(s.cancel(s.sympify(e),extension=I))
        pn,pd=Q.from_sympy(n),Q.from_sympy(d)
        nj,dj=J(R.frompoly(pn),R.frompoly(pn.diff(Qq))),J(R.frompoly(pd),R.frompoly(pd.diff(Qq)))
        return nj/dj
    beta,a,b=[evalrat(data[x]) for x in ['beta','a','b']]
    co=gluing_coefficients(J(-1),beta,a,b)
    A=co[(4,0,0)]
    H=[co[(2,0,2)],co[(2,1,1)],co[(2,2,0)]]
    B=[co[(0,j,4-j)] for j in range(5)]
    g=[sum((H[i]*H[j] for i in range(3) for j in range(3) if i+j==k),J())-4*A*B[k] for k in range(5)]
    assert all(not x.v for x in g)
    assert bool(A.v)
    cone=H[1].v*H[1].v-4*H[0].v*H[2].v
    cone.inv()
    gd=[x.d for x in g]
    yy=s.symbols('y')
    branch=sum(x.expr()*yy**j for j,x in enumerate(gd))
    discr=s.discriminant(branch,yy)
    discr_r=R(discr);discr_r.inv()
    hpol=sum(x.v.expr()*yy**j for j,x in enumerate(H))
    resp=R(s.resultant(branch,hpol,yy));resp.inv()
    if gd[-1]:
        gd[-1].inv()
    else:
        gd[-2].inv(); H[-1].v.inv()
    sig=27*J(I)*reconstruction_scalar(J(-1),beta,a,b)
    assert not sig.v
    sig.d.inv()
    checks += [f'{ff}: {t}' for t in ['double conic identity','nonzero X4 coefficient','nonsingular conic','quartic branch squarefree','branch projection disjoint','simple infinity branch or none, disjoint from projection ramification','simple reconstruction zero']]
    rows.append({'factor':str(ff),'degree':int(s.degree(ff,q)),'conic_discriminant':str(cone.expr()),'branch':str(branch),'branch_discriminant_remainder':str(discr_r.expr()),'projection_resultant_remainder':str(resp.expr()),'sigma_derivative_remainder':str(sig.d.expr())})
    print('passed',ff,flush=True)
(root/'divisor_completeness_checks.json').write_text(json.dumps({'checks':len(checks),'labels':checks,'rows':rows},indent=2))
