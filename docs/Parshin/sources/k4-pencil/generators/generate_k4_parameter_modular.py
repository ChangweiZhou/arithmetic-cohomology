import sympy as s,json
from pathlib import Path
root=str(Path(__file__).resolve().parents[5])+'/';d=json.load(open(root+'docs/Parshin/sources/k4-pencil/coefficients.json'));y=s.symbols('y');q=sum(v*y**i for i,v in enumerate(d['q']));a=2*y**4-3;b=2*y**5+4*y**4-6*y-3;U=y*b*(y-1);A=4*a*a;L=24**8
us=[s.Integer(1)];rs=[s.Integer(15)];uqs=[];rqs=[]
for k in range(21):
 uq,un=s.div(L*U*us[-1],q,y);rq,rn=s.div(L*A*rs[-1]+d['D'][20-k]*un,q,y)
 for p in [uq,un,rq,rn]:assert all(v.q==1 for v in s.Poly(p,y).all_coeffs())
 uqs.append(uq);rqs.append(rq);us.append(un);rs.append(rn)
assert rs[21]==0
expr=lambda p: '+'.join(f'({int(v)})'+(f'*y^{i[0]}' if i[0]>1 else '*y' if i[0] else '') for i,v in s.Poly(p,y).terms()) if p!=0 else '0'
src='''module
public import RequestProject.Parshin.K4Pencil.Certificates
public import RequestProject.Parshin.K4Pencil.Growth
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 0
@[expose] public section
namespace ArithCoh.Parshin.K4Pencil
variable {R : Type*} [CommRing R]
def reductionScale : R := 24^8
'''
for name,ps in [('powerRemainder',us),('hornerRemainder',rs),('powerQuotient',uqs),('hornerQuotient',rqs)]:
 src+=f'def {name} (k : ℕ) (y : R) : R := match k with\n'+''.join(f'  | {k} => {expr(p)}\n' for k,p in enumerate(ps))+'  | _ => 0\n'
src+='''
theorem power_reduction {k : ℕ} (hk : k < 21) (y : R) :
    reductionScale*U y*powerRemainder k y =
      powerRemainder (k+1) y+q y*powerQuotient k y := by
  interval_cases k <;> norm_num [reductionScale,U,b,powerRemainder,q,powerQuotient]
  <;> ring

theorem horner_reduction {k : ℕ} (hk : k < 21) (y : R) :
    reductionScale*(4*(a y)^2)*hornerRemainder k y+
      (lowCoefficient (20-k):R)*powerRemainder (k+1) y =
      hornerRemainder (k+1) y+q y*hornerQuotient k y := by
  interval_cases k <;> norm_num [reductionScale,a,lowCoefficient,powerRemainder,hornerRemainder,q,hornerQuotient]
  <;> ring

def parameterHorner (n : R) : ℕ → R
  | 0 => 15
  | k+1 => n*parameterHorner n k+(lowCoefficient (20-k):R)

theorem parameterHorner_final (n : R) : parameterHorner n 21 = D n := by
  norm_num [parameterHorner,lowCoefficient,D]
  <;> ring

theorem powerRemainder_at_root {y : R} (hq : q y = 0) {k : ℕ} (hk : k ≤ 21) :
    powerRemainder k y = (reductionScale*U y)^k := by
  induction k with
  | zero => simp [powerRemainder]
  | succ k ih =>
    have h := power_reduction (by omega : k < 21) y
    rw [hq,zero_mul,add_zero,ih (by omega)] at h
    rw [pow_succ']
    exact h.symm

theorem hornerRemainder_at_root {y n : R} (hq : q y = 0) (hn : n*U y = 4*(a y)^2)
    {k : ℕ} (hk : k ≤ 21) :
    hornerRemainder k y = (reductionScale*U y)^k*parameterHorner n k := by
  induction k with
  | zero => simp [hornerRemainder,parameterHorner]
  | succ k ih =>
    have h := horner_reduction (by omega : k < 21) y
    rw [hq,zero_mul,add_zero,ih (by omega),powerRemainder_at_root hq hk] at h
    rw [← hn] at h
    rw [parameterHorner,pow_succ']
    linear_combination -h

theorem parameter_root {K : Type*} [Field K] {y : K}
    (h24 : (24:K) ≠ 0) (hU : U y ≠ 0) (hq : q y = 0) : D (Ncoord y) = 0 := by
  have hn : Ncoord y*U y = 4*(a y)^2 := by unfold Ncoord; field_simp
  have h := hornerRemainder_at_root hq hn (k := 21) (by omega)
  rw [parameterHorner_final] at h
  simp only [hornerRemainder] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ h24) hU))
end ArithCoh.Parshin.K4Pencil
'''
open(root+'RequestProject/Parshin/K4Pencil/Parameter.lean','w').write(src)
print(len(src))
