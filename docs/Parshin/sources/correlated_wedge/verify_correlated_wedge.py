#!/usr/bin/env python3
"""Independent exact and numerical check of the collapsing Picard fibres.

Includes normalization conversion against the ordered-minor convention in
RequestProject/Parshin/Petri_branch/Plucker.lean.
Does NOT assert a stable-curve/Arakelov theorem or execute Lean.
"""
from __future__ import annotations
import json, math
from pathlib import Path
import numpy as np
import sympy as s

out = Path(__file__).with_name("verification_receipt.json")
I=s.I
rho_exact=(1+I*s.sqrt(3))/2
zeta_exact=[(1+I)/s.sqrt(2),(-1+I)/s.sqrt(2),(-1-I)/s.sqrt(2),(1-I)/s.sqrt(2)]
bs_exact=[s.Integer(0),s.Integer(1),rho_exact]
assert s.simplify(rho_exact**2-rho_exact+1)==0
assert s.simplify(rho_exact*(rho_exact-1)+1)==0
assert all(s.simplify(z**4+1)==0 for z in zeta_exact)

x0,x1,x2,b0,b1,b2=s.symbols('x0 x1 x2 b0 b1 b2')
chosen=[(x0,b0),(x1,b0),(x2,b0),(x0,b1),(x1,b1),(x0,b2)]
selected6=s.Matrix([[1,x,x*x,b,x*b,b*b] for x,b in chosen]);
expected6=(b0-b1)**2*(b0-b2)*(b1-b2)*(x0-x1)**2*(x0-x2)*(x1-x2)
assert s.expand(selected6.det()-expected6)==0
selected3=s.Matrix([[1,x0,b0],[1,x0,b1],[1,x1,b0]])
expected3=-(b0-b1)*(x0-x1)
assert s.expand(selected3.det()-expected3)==0
sub={x0:zeta_exact[0],x1:zeta_exact[1],x2:zeta_exact[2],b0:0,b1:1,b2:rho_exact}
v6=s.simplify(expected6.subs(sub));v3=s.simplify(expected3.subs(sub))
assert s.simplify(s.expand_complex(v6*s.conjugate(v6)/(v3*s.conjugate(v3))**4)-2)==0

lam=s.Symbol('lambda',positive=True)
assert s.prod([1,1,1,lam,lam,lam**2])==lam**4
E1_limit=s.Matrix([[1,x,b] for x in zeta_exact for b in bs_exact])/s.sqrt(2)
E2_limit=s.Matrix([[1,x,x*x,b,x*b,b*b] for x in zeta_exact for b in bs_exact])/2
G1=s.simplify(E1_limit.conjugate().T*E1_limit)
G2=s.simplify(E2_limit.conjugate().T*E2_limit)
assert s.simplify(G1.det()-72)==0
assert s.simplify(G2.det()-9)==0
Q=s.simplify(s.sqrt(G2.det())/(s.sqrt(G1.det())**4))
assert Q==s.Rational(1,1728)
ordered=s.simplify(s.sqrt(s.factorial(6))/s.factorial(3)**2*Q)
assert s.simplify(ordered-s.sqrt(5)/5184)==0

rho=complex(rho_exact.evalf())
zeta=np.array([complex(z.evalf()) for z in zeta_exact]);bs=np.array([0+0j,1+0j,rho])

def arch_eval(t:float):
    lam=t**(-1/3);eps=t**(-3/4)
    vals=[]
    for b in bs:
        roots=np.roots([1,0,0,eps,1-b**3/t])
        vals.extend((x,b) for x in roots)
    X=np.array([x for x,b in vals]);B=np.array([b for x,b in vals]);
    Y=lam*B;u=np.sqrt(1+abs(X)**2+abs(Y)**2)
    A1=np.column_stack([np.ones_like(X),X,B])/u[:,None]
    A2=np.column_stack([np.ones_like(X),X,X**2,B,B*X,B**2])/u[:,None]**2
    E1=A1*np.array([1,1,lam]);E2=A2*np.array([1,1,1,lam,lam,lam**2])
    def log_plucker(a):
        ss=np.linalg.svd(a,compute_uv=False)
        assert np.min(ss)>0
        return float(np.log(ss).sum())
    log1,log2=log_plucker(E1),log_plucker(E2)
    lt1,lt2=log_plucker(A1),log_plucker(A2)
    assert abs(log1-(lt1+math.log(lam)))<1e-8
    assert abs(log2-(lt2+4*math.log(lam)))<1e-8
    return {'t':int(t),'log_Pl1':log1,'log_Pl2':log2,'log_quotient':log2-4*log1,
            'log_tilde_Pl1':lt1,'log_tilde_Pl2':lt2}

num=[arch_eval(float(t)) for t in [10,100,1000,10000,1000000]]
assert abs(num[-1]['log_quotient']+math.log(1728))<1e-8
assert abs(num[-1]['log_Pl1']-(-math.log(1000000)/3+math.log(6*math.sqrt(2))))<1e-3
assert abs(num[-1]['log_Pl2']-(-4*math.log(1000000)/3+math.log(3)))<1e-3
receipt={
 'scope':'Picard collapsing-fibre Euclidean/FS normalized exterior Plucker; no stable-metric conclusion',
 'passed':True,
 'exact':{'det_G1':'72','det_G2':'9','increasing_subsets_limit':'1/1728',
          'ordered_row_functions_limit':'sqrt(5)/5184',
          'selected_minor_ratio_abs':'sqrt(2)',
          'sym2_det_weight':'lambda^4'},
 'numerics':num,
 'lean_kernel_check':False,
 'github_write':False,
}
out.write_text(json.dumps(receipt,indent=2)+'\n')
print('Exact Gram determinants',G1.det(),G2.det())
print('Increasing-index Plucker ratio',Q,'ordered convention',ordered)
for row in num:
    print(row['t'],*(round(row[k],9) for k in ['log_Pl1','log_Pl2','log_quotient']))
print('PASS')
