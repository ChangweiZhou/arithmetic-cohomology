#!/usr/bin/env python3
"""Independent exact checks for the concrete genus-three quartic F_{10031}.
Requires Python >=3.10 and SymPy; no floating point arithmetic.
All modular gcd checks are over complete algebraic closures through separability,
so rational point enumeration is not substituted for geometric smoothness.
The translation from nodal data and discriminant to a stable arithmetic model
and the analytic Rouché estimates remain standard mathematical lemmas external
 to this script; this is not Lean verification.
"""
import math, json
from pathlib import Path
import sympy as sp

t=10031
primes={'t':[7,1433], 't+2':[79,127], 'Q':[1297,1241957], 'A':[2029,77878579,131159911]}
exceptions=[2,3,5,11,13,19,61,109,137,149]
T,s,r=sp.symbols('T s r')
A=2048*T**4-9728*T**3+2880*T**2+30456*T-30375
Q=16*T**2+88*T+125
D=4*T*(T+2)*Q*A**2
values={'t':t,'t+2':t+2,'Q':int(Q.subs(T,t)),'A':int(A.subs(T,t))}

def prime_trial(n):
    if n<2: return False
    for d in range(2,math.isqrt(n)+1):
        if n%d==0:return False
    return True

for name,ps in primes.items():
    assert all(prime_trial(p) for p in ps),(name,ps)
    assert math.prod(ps)==values[name],(name,values[name],ps)
    assert len(set(ps))==len(ps)
allps=[p for ps in primes.values() for p in ps]
assert len(allps)==9 and len(set(allps))==9
assert not set(allps)&set(exceptions)
assert t%2==1
Dt=abs(int(D.subs(T,t)))
assert Dt==4*values['t']*values['t+2']*values['Q']*values['A']**2
assert all(Dt%p for p in exceptions if p!=2)
assert (Dt%8)==4 # v2 exactly two
assert sp.Poly(A,T).degree()==4 and sp.Poly(Q,T).degree()==2

# For odd bad primes, use the independent low-degree singular-locus
# equations rather than a high-degree finite field point-count sample.
h=s**4+2*s**3-8*s-1
Rt=(8*T-16)*s**3-12*s**2-9*s-1
fdiag=(T+2)*r**4-2*r**3-r**2+1
hessdiag=r*(3*r+2)*(16*r-1)
checks=[]
for name,ps in primes.items():
  for p in ps:
    if name=='A':
      gcd=sp.gcd(sp.Poly(h,s,modulus=p),sp.Poly(Rt.subs(T,t),s,modulus=p))
      assert gcd.degree()==1,(name,p,gcd)
      # A-branch critical point is away from symmetric diagonal and all
      # denominators and Hessian degeneracy polynomials.
      forbidden=[s,8*s+1,1-8*s,4*s*s+6*s+1]
      for x in forbidden:
        assert sp.gcd(gcd,sp.Poly(x,s,modulus=p)).degree()==0,(name,p,x)
      # p(x,y) nonzero: s nonzero and 8s+1 invertible.
      branch_nodes=2
    elif name=='Q':
      gcd=sp.gcd(sp.Poly(fdiag.subs(T,t),r,modulus=p),
                 sp.Poly(sp.diff(fdiag,r).subs(T,t),r,modulus=p))
      assert gcd.degree()==1,(name,p,gcd)
      assert sp.gcd(gcd,sp.Poly(hessdiag,r,modulus=p)).degree()==0
      branch_nodes=1
    elif name=='t':
      assert t%p==0 and 75%p!=0
      branch_nodes=1
      gcd=None
    elif name=='t+2':
      assert (t+2)%p==0 and 15%p!=0
      branch_nodes=1
      gcd=None
    checks.append({'prime':p,'branch':name,'nodes':branch_nodes,
                   'node_thickness_expected':1,'gcd':str(gcd.as_expr()) if gcd else None})

# Characteristic two: actual homogeneous Jacobian, special fibre, and
# local affine quadratic tangent cone checked as exact polynomial identities.
X,Y,Z,u,v=sp.symbols('X Y Z u v')
F=X**4+Y**4+Z**4-X*Y*Z*(X+Y+Z)+T*X**2*Y**2
f2=sp.Poly(F.subs(T,t),X,Y,Z,modulus=2)
for deriv,expr in [(sp.diff(F,X),Y*Z*(Y+Z)),
                   (sp.diff(F,Y),X*Z*(X+Z)),
                   (sp.diff(F,Z),X*Y*(X+Y))]:
  assert sp.Poly((deriv-expr).subs(T,t),X,Y,Z,modulus=2).is_zero
for coords in [(0,1,1),(1,0,1)]:
  assert int(F.subs({X:coords[0],Y:coords[1],Z:coords[2],T:t}))==2
local=sp.Poly(sp.expand(F.subs({X:u,Y:1,Z:1+v,T:t})),u,v,modulus=2)
quad=sp.Poly(sum(c*u**a*v**b for (a,b),c in local.terms() if a+b==2),u,v,modulus=2)
assert sp.Poly(quad.as_expr()-u*v,u,v,modulus=2).is_zero
# At these nodes F=2 mod4 and all affine first derivatives are even;
# in the 2-adic regular ambient local ring, F is not in m^2 because
# its constant has valuation 1. Hence the total space is regular and
# the characteristic-two nodes have smoothing thickness 1.

# Direct projective singular-scheme certificates and regular-total-space
# checks, without assuming the plane/stable discriminant equality.
fa=sp.expand(F.subs({T:t,Z:1}))
fx=sp.diff(fa,X); fy=sp.diff(fa,Y)
hess=sp.expand(sp.det(sp.hessian(fa,(X,Y))))
# Rational coordinates of ALL geometric nodes, including conjugate pairs.
# A simple Groebner basis and a Hessian-unit certificate prove that these
# tables describe the full singular locus even over Fpbar.
finite_nodes={
  2:[(0,1),(1,0)],
  7:[(1,1)],1433:[(1,1)],
  1297:[(35,35)],1241957:[(600910,600910)],
  2029:[(1587,1245),(1245,1587)],
  77878579:[(76427772,51886683),(51886683,76427772)],
  131159911:[(88848881,40214276),(40214276,88848881)]
}
infinite_nodes={79:[(-1,0)],127:[(-1,0)]} # chart Y=1, coords (X,Z)
local_certs=[]
for prime in sorted(set([2]+allps)):
    g=sp.groebner([fa,fx,fy],Y,X,order='lex',modulus=prime)
    gh=sp.groebner([fa,fx,fy,hess],Y,X,order='lex',modulus=prime)
    assert [z.as_expr() for z in gh.polys]==[1],(prime,'degenerate affine Hessian')
    # Direct projective infinity chart: any point with Z=0 has Y != 0.
    finfty=F.subs({T:t,X:u,Y:1,Z:0})
    fxinf=sp.diff(F,X).subs({T:t,X:u,Y:1,Z:0})
    fzinf=sp.diff(F,Z).subs({T:t,X:u,Y:1,Z:0})
    gcd_inf=sp.gcd(sp.gcd(sp.Poly(finfty,u,modulus=prime),
                              sp.Poly(fxinf,u,modulus=prime)),
                       sp.Poly(fzinf,u,modulus=prime))
    if prime in infinite_nodes:
      assert gcd_inf.as_expr()==u+1,(prime,gcd_inf)
      assert [z.as_expr() for z in g.polys]==[1],(prime,'affine extra')
    else:
      assert gcd_inf.degree()==0,(prime,'infinity extra',gcd_inf)
    # Quotient algebra length of affine Jacobian support from lex GB:
    # for listed nodes, finite reduced coordinate algebra is explicitly
    # linearly or quadratically presented. Check its dimension by shape.
    expected=len(finite_nodes.get(prime,[]))
    G=[z.as_expr() for z in g.polys]
    if expected==0: assert G==[1]
    elif expected==1:
      assert len(G)==2 and all(sp.total_degree(gp)<=1 for gp in G),(prime,G)
    elif expected==2:
      assert len(G)==2 and sorted(sp.total_degree(gp) for gp in G)==[1,2],(prime,G)
      # Discriminant / derivative test proves the quadratic has distinct
      # roots even over an algebraic closure.
      quads=[gp for gp in G if sp.total_degree(gp)==2]
      assert len(quads)==1
      q=sp.Poly(quads[0],X,modulus=prime)
      assert q.degree()==2 and sp.gcd(q,q.diff()).degree()==0,(prime,q)
    if prime in finite_nodes:
      for xx,yy in finite_nodes[prime]:
        subs={X:xx,Y:yy}
        fval=int(fa.subs(subs))
        assert fval%prime==0 and int(fx.subs(subs))%prime==0 and int(fy.subs(subs))%prime==0
        assert int(hess.subs(subs))%prime!=0,(prime,xx,yy,'Hessian')
        assert fval%(prime**2)!=0,(prime,xx,yy,'total not regular')
        local_certs.append({'prime':prime,'chart':'Z=1','coordinates':[xx,yy],
                 'F_over_p_mod_p':(fval//prime)%prime,
                 'Hessian_mod_p':int(hess.subs(subs))%prime,
                 'regular_total_space':True})
    if prime in infinite_nodes:
      # Chart Y=1, with local coordinates X,Z.
      fY=sp.expand(F.subs({T:t,Y:1}))
      hhY=sp.expand(sp.det(sp.hessian(fY,(X,Z))))
      for xx,zz in infinite_nodes[prime]:
        subs={X:xx,Z:zz}
        fval=int(fY.subs(subs))
        assert fval%prime==0
        assert int(sp.diff(fY,X).subs(subs))%prime==0
        assert int(sp.diff(fY,Z).subs(subs))%prime==0
        assert int(hhY.subs(subs))%prime!=0
        assert fval%(prime**2)!=0
        local_certs.append({'prime':prime,'chart':'Y=1','coordinates':[xx,zz],
              'F_over_p_mod_p':(fval//prime)%prime,
              'Hessian_mod_p':int(hhY.subs(subs))%prime,
              'regular_total_space':True})
    print('SCHEME CHECK',prime,'affine GB:',G,'infinity gcd:',gcd_inf.as_expr())
assert len(local_certs)==14 and all(q['regular_total_space'] for q in local_certs)
print('PASS: every special-fibre node is ordinary and has regular TOTAL SPACE directly by F mod p^2 (14/14).')

# Determine exact discriminant valuations at all bad primes.
dictval={2:2}
for x in checks:dictval[x['prime']]=x['nodes']
assert math.prod(p**e for p,e in dictval.items())==Dt

# The strict Noether / Wilms bound if the global and archimedean bridges
# are established:
# W-3D < -30 log t -6 log C -86 log 2 + 36 log pi,
# C=3/(2^10 * 10^12).
# Using pi < 4 and 3 > 2, this is less than
# -30 log t + 72 log 10 + 40 log 2.
# For t>=10000, <= -48 log 10+40 log2 < -8 log 2 < 0.
assert t>=10000 and (48>40) and (10>2)

print('PARAMETER',t)
print('POLYNOMIAL VALUES',values)
print('EXCEPTIONAL ODD PRIMES ALL GOOD:',exceptions[1:])
print('FINITE NODAL LEDGER:')
for x in sorted(checks,key=lambda a:a['prime']):
  print(f"p={x['prime']}: {x['nodes']} ordinary node(s) from {x['branch']}; local thickness candidate 1; gcd={x['gcd']}")
print('p=2: exactly two split ordinary nodes; valuation-one constant, total regularity certificate')
print('TOTAL NODES:',sum(dictval.values()),'GEOMETRIC BAD PRIMES:',len(dictval))
print('DISCRIMINANT',Dt,'DIGITS',len(str(Dt)))
print('EFFECTIVE NUMERICAL CLOSURE: if geometric and metric identifications hold, W-3D < -8 log 2 for this t.')
print('EXACT CHECKS PASSED')

receipt={'parameter':t,'quartic':'X^4+Y^4+Z^4-XYZ(X+Y+Z)+tX^2Y^2',
 'polynomial_factor_values':{k:str(v) for k,v in values.items()},
 'proven_prime_factors_by_trial_division':primes,
 'discriminant':str(Dt),'discriminant_valuation_ledger':{str(p):e for p,e in sorted(dictval.items())},
 'prime_checks':checks,'full_singular_regular_local_certificates':local_certs,'exceptional_odd_good_reduction':exceptions[1:],
 'geometric_boundary':'actual projective-stable nodal model and compatibility with Mumford boundary require standard geometry proof; not Lean certified',
 'analytic_boundary':'Rouche patch proof and Hodge restriction as in iteration XV; not Lean certified',
 'conditional_noether_bound':'W-3D < -30 log t +72 log 10+40 log 2 < -8 log 2, t>=10000',
 'published_to_github':False,'lean_kernel_verified':False}
Path(__file__).with_name('genus3_iteration_xvi_receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
