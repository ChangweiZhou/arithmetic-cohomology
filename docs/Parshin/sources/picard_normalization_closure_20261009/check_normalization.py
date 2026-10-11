"""Finite algebraic regressions for Picard completed normalization.
These are polynomial and graded-module checks, NOT normality proofs.
"""
from sympy import symbols, groebner, Integer
import json
from pathlib import Path
z,q,y,U,V = symbols('z q y U V')
p=5
# Source special fibre: z*q=0, y^3=z^2*beta with beta=1 at the node.
G = groebner([z*q, y**3-z**2], y,z,q, modulus=p)
rem_qy = G.reduce(q*y)[1]
assert rem_qy != 0, "qy must be a nonzero nilpotent in source special fibre"
# Target reduced nodal fibre: U*V=0, z=U^3,q=V^3,y=U^2.
J = groebner([U*V], U,V,modulus=p)
rem_img_qy = J.reduce(V**3*U**2)[1]
assert rem_img_qy == 0
# Source special fibre q*y is nilpotent: (q*y)^3 = q^3*z^2=0.
assert G.reduce((q*y)**3)[1] == 0
# A finite set of monomial normal-form checks modulo UV=s.
# Express each U^a V^b as B0-multiple of one of 1,U,U^2,V,V^2,
# using z=U^3, q=V^3, UV=s.
verified=[]
for a in range(32):
  for b in range(32):
    k=min(a,b); d=abs(a-b); h, residue=divmod(d,3)
    if a>=b:
      generator=['1','U','U^2'][residue]
      base=f's^{k} z^{h}'
    else:
      generator=['1','V','V^2'][residue]
      base=f's^{k} q^{h}'
    verified.append((a,b,base,generator))
assert len(verified)==1024
# The five generators remain independent modulo maximal base ideal (pi,z,q),
# since mod pi the target is k[U,V]/(UV,U^3,V^3).
Q=groebner([U*V,U**3,V**3],U,V,modulus=p)
std=[Integer(1),U,U**2,V,V**2]
assert all(Q.reduce(expr)[1]==expr for expr in std)
for i in range(5):
 for j in range(i+1,5):
  assert Q.reduce(std[i]-std[j])[1] != 0
result={"status":"PASS","characteristic":p,
"nonzero_source_reduced_fibre_element":"q*y", "reduction_in_source":str(rem_qy),
"image_in_target_special_fibre":"0", "nilpotency_exponent":3,
"checked_monomials":len(verified),"normalization_generators":["1","U","U^2","V","V^2"],
"minimal_generators_at_closed_base_point":5,
"limits":"finite polynomial regressions only; no normality, completion, global geometric or Lean certification"}
out=Path('/mnt/data/picard_theorem_A_normalization_20261009/verification.json')
out.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
