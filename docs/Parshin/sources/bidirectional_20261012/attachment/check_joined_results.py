from pathlib import Path
import contextlib,io,json,itertools,math
from fractions import Fraction
import runpy
import sympy as s
ROOT=Path(__file__).parent
with contextlib.redirect_stdout(io.StringIO()):
    d=runpy.run_path(str(ROOT/'obstruction_algebra.py'))
q=d['q']; ii=s.I
rows=json.loads((ROOT/'gluing_variants.json').read_text())
def raw(row):
    cn,fn=s.sympify(row['numerator_factors']);cd,fd=s.sympify(row['denominator_factors'])
    return cn*s.prod(f**e for f,e in fn)/(cd*s.prod(f**e for f,e in fd))
sigmas=[s.cancel(raw(row),extension=ii) for row in rows.values()]
expected=d['c']*(d['S'].as_expr()+ii*d['T'].as_expr())/d['D'].as_expr()
assert s.cancel(sigmas[0]-expected,extension=ii)==0
# Independently lift the two previously ramified degree-one places above 89.
U,V=451080529,9184114578
p=89; modulus=p*p; k=V*pow(U,-1,modulus)%modulus
z=65; z=(z-(z**3+k*k*z*z+144*z+16*k*k)*pow(3*z*z+2*k*k*z+144,-1,modulus))%modulus
r=18
R=lambda x:(z+16)*x**4+8*(z-4)*x**3-48*x*x+16*(z+4)*x-4*z+64
Rp=lambda x:4*(z+16)*x**3+24*(z-4)*x*x-96*x+16*(z+4)
r=(r-R(r)*pow(Rp(r),-1,modulus))%modulus
checks=[]
def evalq(expr,iv):
    value=s.cancel(expr.subs({q:r,ii:iv}))
    num,den=s.fraction(value)
    return int(num)*pow(int(den),-1,modulus)%modulus
for i0 in (34,55):
    ilift=(i0-(i0*i0+1)*pow(2*i0,-1,modulus))%modulus
    vals=[evalq(sg,ilift) for sg in sigmas]
    assert vals[0]%89==0 and vals[0]!=0
    assert all(v%89 for v in vals[1:])
    checks.append({'p':89,'i_residue':i0,'q_mod_p2':r,'sigmas_mod_p2':vals,'new_pairing_obstruction_units':True})
# Coefficient-level local parity budget (only for the normalized double-conic chart).
parity=[]
for m in range(1,25):
    h=Fraction(m,2);diff=Fraction(m%2,2);squ= m//2
    assert h-Fraction(9,4)*diff==squ-Fraction(5,8)*(m%2)
    parity.append({'m':m,'normalized_contact':str(h),'quadratic_different':str(diff),'signed_entry':str(h-Fraction(9,4)*diff)})
# Actual C_2 eigenspace calculation for a bielliptic genus-three Jacobian.
trips=list(itertools.combinations(range(6),3));signs=(1,1,-1,-1,-1,-1)
inv=[t for t in trips if math.prod(signs[j] for j in t)==1]
assert len(inv)==12
# wedge^2 of four-dimensional symplectic space, basis 01,02,03,12,13,23.
c=s.Matrix([[1,0,0,0,0,1]]);theta=s.Matrix([1,0,0,0,0,1])
P=s.eye(6)-theta*c/2
assert P*P==P and P.rank()==5 and c*P==s.zeros(1,6)
assert s.kronecker_product(s.eye(2),P).rank()==10
S=14.166479126384344;H=17.26843612792635
out={'sigma_recomputed_from_HSS_equals_inventory':True,'old_prime89_switch_checks':checks,
 'parity_budget_examples':parity,'bielliptic_primitive_invariant_rank':10,
 'Prym_primitive_projector_rank':5,'partial_regulator_finite_change':(7/3)*H-3*S/4,
 'selected_BMY_contact_field_entry':-1.25*H,
 'status':'exact algebra and local parity controls; not a full BMY score or new full field discriminant'}
(ROOT/'joined_results.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if k!='parity_budget_examples'},indent=2))
