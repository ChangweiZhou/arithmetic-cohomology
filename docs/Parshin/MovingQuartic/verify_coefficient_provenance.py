#!/usr/bin/env python3
"""Exact provenance checks, not a Lean proof or universal resultant producer.
The coefficient JSON is supplied research data. No point fitting is used.
"""
import hashlib, json
from pathlib import Path
import sympy as S
root = Path(__file__).resolve().parent
M, a, c, k = S.symbols('M a c k')
source = root / 'critical_coefficients.json'
data = json.loads(source.read_text())
polys = [S.Poly(S.sympify(data[str(i)], locals={'M': M}), M) for i in range(14)]
G = S.Poly(S.expand(sum(polys[i].as_expr().subs(M, a+c)*a**(13-i)
                        for i in range(14))), a, c)
G2 = S.Poly(G.as_expr().subs({a:k*k, c:2}), k)
expected = [1579319996230400, -10413536079801600, 29616097414361600,
 -47294871702140000, 46446471241833100, -29246702939536000,
 12220521999618400, -3414209839193600, 457415398265600,
 74454694348800, -36147291264000, 10283805696000,
 957567590400, -18964480000, 72351744000, 6710886400]
assert [G2.nth(2*i) for i in range(16)] == expected
assert all(G2.nth(i)==0 for i in range(1,31,2))
assert G.total_degree()==21 and G2.degree()==30
prime_bounds={}
for p, order in [(2,8),(5,2),(3907,1),(63160673,1)]:
 def val(n):
  count=0
  while n%p==0:
   n//=p;count+=1
  return count
 assert val(expected[0])==order
 bound=min(val(int(expected[i]))+2*i for i in range(1,16))
 assert bound>order
 prime_bounds[str(p)]={'constant_order':order,'nonconstant_lower_bound':bound}
assert prime_bounds=={'2':{'constant_order':8,'nonconstant_lower_bound':10},
 '5':{'constant_order':2,'nonconstant_lower_bound':4},
 '3907':{'constant_order':1,'nonconstant_lower_bound':2},
 '63160673':{'constant_order':1,'nonconstant_lower_bound':2}}
result={'passed':True,'scope':'Exact supplied-candidate coefficient provenance only; not geometric discriminant identification.',
 'input_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
 'candidate_total_degree':21,'even_specialization_degree':30,
 'candidate_G2_even_coefficients':expected,'prime_dominance_bounds':prime_bounds}
(root/'COEFFICIENT_DIAGNOSTICS.json').write_text(json.dumps(result,sort_keys=True,indent=2)+'\n')
print(json.dumps(result,sort_keys=True,indent=2))
