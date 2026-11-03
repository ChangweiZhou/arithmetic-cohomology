import RequestProject.Parshin.IterationThirtyThree.FamilyAlgebra
import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.IterationThirtyThree
variable {R : Type*} [CommRing R]
/-- Actual Weierstrass model. Its identification with the quartic quotient's
Jacobian is not part of this definition or an assumed theorem. -/
def quotientModel (c : R) : WeierstrassCurve R := ⟨0,-2*c,0,c^2-4,0⟩

theorem model_invariants (c : R) :
    (quotientModel c).c₄=16*(c^2+12) ∧
    (quotientModel c).Δ=256*(c^2-4)^2 := by
  simp [quotientModel,WeierstrassCurve.c₄,WeierstrassCurve.Δ,
    WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,WeierstrassCurve.b₈]
  constructor <;> ring

theorem model_isElliptic {K : Type*} [Field K] [CharZero K] (c : K)
    (hc : c^2-4≠0) : (quotientModel c).IsElliptic := by
  constructor
  rw [(model_invariants c).2]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (by norm_num) (pow_ne_zero _ hc))

theorem model_j {K : Type*} [Field K] [CharZero K] (c : K)
    (hc : c^2-4≠0) :
    letI := model_isElliptic c hc
    (quotientModel c).j=16*(c^2+12)^3/(c^2-4)^2 := by
  letI := model_isElliptic c hc
  rw [WeierstrassCurve.j]
  simp only [Units.val_inv_eq_inv_val,WeierstrassCurve.coe_Δ']
  rw [(model_invariants c).1,(model_invariants c).2]
  field_simp
  ring

def quotientParameter {K : Type*} [Field K] (n b : K) := b+n/(n-1)

theorem quotient_factor_identities {K : Type*} [Field K] (n b : K)
    (hn : n-1≠0) :
    quotientParameter n b-2=factorP n b/(n-1) ∧
    quotientParameter n b+2=factorM n b/(n-1) := by
  unfold quotientParameter factorP factorM
  constructor <;> field_simp <;> ring

/-- Denominator factorization for the actual Weierstrass model parameter. -/
theorem quotient_denominator {K : Type*} [Field K] (n b : K)
    (hn : n-1≠0) :
    (quotientParameter n b)^2-4=factorP n b*factorM n b/(n-1)^2 := by
  have hp := quotient_factor_identities n b hn
  calc
    _=(quotientParameter n b-2)*(quotientParameter n b+2) := by ring
    _=_ := by rw [hp.1,hp.2];field_simp

/-- Explicit open-chart map from the normalized even quartic to the
Weierstrass equation above; no Jacobian identification is assumed. -/
theorem quartic_to_cubic {K : Type*} [Field K] [CharZero K]
    (c x y : K) (hx : x≠0) (hy : y^2=x^4+c*x^2+1) :
    let z := 2*(y+1)/x^2+c
    (2*z/x)^2=z^3-2*c*z^2+(c^2-4)*z := by
  dsimp only
  field_simp
  linear_combination -4*(2*y+2+c*x^2)*hy

end ArithCoh.Parshin.IterationThirtyThree
