#!/usr/bin/env python3
"""Exact symbolic certificates; no numerical search and no repository writes."""
import json
import sympy as S
x,y,z,h=S.symbols('x y z h')
a,b,c,d,e,f=S.symbols('a b c d e f')
qcoords=(a,b,c,d,e,f)
Z=S.Matrix([[a,d,e],[d,b,f],[e,f,c]])
adj=Z.adjugate()
rank_polys=[adj[0,0],adj[0,0]+adj[1,1],S.trace(adj)]
rank_matrices=[S.hessian(q,qcoords)/2 for q in rank_polys]
assert [m.rank() for m in rank_matrices]==[3,4,6]
for q in rank_polys:
    assert S.expand(q.subs({a:x*x,b:y*y,c:z*z,d:x*y,e:x*z,f:y*z}))==0
# Degree2 Veronese multiplication map: six generators span its entire kernel.
mons2=(x*x,y*y,z*z,x*y,x*z,y*z)
mons4=[x**i*y**j*z**(4-i-j) for i in range(5) for j in range(5-i)]
cols=[]
for i in range(6):
    for j in range(i,6):
        p=S.Poly(mons2[i]*mons2[j],x,y,z)
        cols.append(S.Matrix([p.coeff_monomial(m) for m in mons4]))
mult=S.Matrix.hstack(*cols)
assert mult.rank()==15 and len(mult.nullspace())==6
# Rank3 relation and a squarefree concurrent-lines member on the fixed line.
A,B,C,k,t=S.symbols('A B C k t',nonzero=True)
Q=S.Matrix([[0,0,0,0],[0,0,0,S.Rational(1,2)],
            [0,0,-1,0],[0,S.Rational(1,2),0,0]])
M=S.Matrix([[A,0,0,B/2],[0,0,0,k/2],
            [0,0,-k,0],[B/2,k/2,0,C]])
assert S.factor(M.det())==A*k**3/4
assert S.factor((Q-t*M).det())==A*t*(k*t-1)**3/4
critical=Q-M/k
assert critical.rank()==2
assert S.factor(critical.extract([0,3],[0,3]).det())==(4*A*C-B**2)/(4*k**2)
# Exact unrotated reduced-slice elimination.
k3,k4,rho,l3,l4,R2,u1,u2,u3,u4=S.symbols('k3 k4 rho l3 l4 R2 u1 u2 u3 u4')
L=k3*l3*l3+k4*l4*l4
R1=R2-L/2
qs=(h*h+R1,h*h+R2,l3*h+k4*l4*rho,l4*h-k3*l3*rho)
p=sum(ui*qi**2 for ui,qi in zip((u1,u2,u3,u4),qs))
assert S.expand(S.expand(p).coeff(h,1)-2*rho*l3*l4*(u3*k4-u4*k3))==0
binb=S.expand(qs[0]**2-qs[1]**2+k3*qs[2]**2+k4*qs[3]**2)
assert S.simplify(binb-L*(L/4-R2+k3*k4*rho*rho))==0
# Independent A4 scaling and the hyperelliptic budget.
lam=S.Rational(4,10); delta1=S.Rational(1,10)
H=S.Integer(4)-9*lam-3*delta1
assert H==S.Rational(1,10)
# Exact advertised cubic signature and corrected degree2 numerical signature.
k_cubic=-2+5*S.Rational(1,2)+S.Rational(3,4)+S.Rational(5,6)
H_cubic=S.Rational(5,2)
mu_cubic=H_cubic/(3*k_cubic); rho_cubic=S.Rational(9,4)*k_cubic/H_cubic
assert (mu_cubic,rho_cubic)==(S.Rational(2,5),S.Rational(15,8))
k_degree2=-2+S.Rational(1,2)+2*S.Rational(1,2)+S.Rational(9,10)
H_degree2=S.Rational(1,2)+H
assert (H_degree2/(3*k_degree2),S.Rational(9,4)*k_degree2/H_degree2)==(S.Rational(1,2),S.Rational(3,2))
print(json.dumps({
  'status':'all_exact_assertions_passed',
  'veronese_multiplication_rank':15,'veronese_quadric_kernel_dimension':6,
  'nonzero_veronese_relation_ranks':[3,4,6],
  'concurrent_lines_matrix_determinant':str(S.factor(M.det())),
  'pencil_determinant':str(S.factor((Q-t*M).det())),
  'critical_pencil_corank':2,
  'critical_minor':str(S.factor(critical.extract([0,3],[0,3]).det())),
  'unrotated_h_coefficient':str(S.factor(S.expand(p).coeff(h,1))),
  'A4_lambda_correction':str(lam),'A4_delta1':str(delta1),'A4_H':str(H),
  'advertised_cubic_mu':str(mu_cubic),'advertised_cubic_rho':str(rho_cubic),
  'corrected_degree2_signature_mu':'1/2','corrected_degree2_signature_rho':'3/2',
  'scope':'symbolic algebra certificates; general geometric proof in accompanying audit; no actual stress row'
},indent=2))
