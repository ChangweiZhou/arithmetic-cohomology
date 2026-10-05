module
public import RequestProject.Parshin.Results
public import Mathlib.Tactic.FunProp

/-! # Weighted branch invariants and collision ramification
The identities use the unequal weights 2 and 3. They do not identify the
extra smooth factors of the equal-weight Jacobian with stable bad reduction.
-/
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Ramification
section Ring
variable {R : Type*} [CommRing R]
def branchI (a b : R) := a^2+a*b+b^2
def branchJ (a b : R) := (a-b)*(2*a+b)*(a+2*b)
def collision (a b : R) := a*b*(a+b)
def weightedJacobian (a b : R) : Matrix (Fin 2) (Fin 2) R :=
  !![2*a+b,a+2*b; 3*(2*a^2+2*a*b-b^2),3*(a^2-2*a*b-2*b^2)]

theorem branch_syzygy (a b : R) : 4*branchI a b^3-branchJ a b^2 = 27*collision a b^2 := by
  unfold branchI branchJ collision
  ring

theorem weighted_jacobian (a b : R) : (weightedJacobian a b).det = -27*collision a b := by
  simp [weightedJacobian, Matrix.det_fin_two, collision]
  ring

theorem equal_weight_jacobian (a b : R) :
    (3*branchI a b^2)*(2*branchJ a b)*(weightedJacobian a b).det =
      -162*branchI a b^2*branchJ a b*collision a b := by
  rw [weighted_jacobian]
  ring

theorem centered_cubic {K : Type*} [Field K] (h3 : (3:K) ≠ 0) (a b T : K) :
    (T-(2*a+b)/3)*(T-(b-a)/3)*(T+(a+2*b)/3) =
      T^3-branchI a b/3*T-branchJ a b/27 := by
  unfold branchI branchJ
  have h27 : (27:K) ≠ 0 := by
    convert pow_ne_zero 3 h3 using 1 <;> norm_num
  field_simp [h3,h27]
  <;> ring

theorem normalized_invariants (c k : R) :
    branchI (c*(1-k)) (c*k) = c^2*(k^2-k+1) ∧
    branchJ (c*(1-k)) (c*k) = c^3*((k+1)*(k-2)*(2*k-1)) := by
  unfold branchI branchJ
  constructor <;> ring

/-- The square of the already proved lattice determinant is the divided
weighted collision factor. This is not a second index saving. -/
theorem lattice_collision_bridge (qa qb qc h a b : R)
    (hqa : qa^2 = a) (hqb : qb^2 = b) (hqc : qc^2 = a+b) :
    (intersectionMatrix qa qb qc h).det^2 = collision a b := by
  rw [intersectionMatrix_det, mul_pow, mul_pow, hqa, hqb, hqc]
  rfl

/-- Resultant multiplicativity/normalization is the standard input. The
specific cyclic-quartic prefactor, including its power of 2, is deduced. -/
theorem cyclic_discriminant {K : Type*} [Field K] [CharZero K] (a b res disc : K)
    (hres : res = 4^9*(4^2*collision a b^2)^3) (hdisc : disc = res/4^7) :
    disc = 2^16*collision a b^6 := by
  rw [hdisc,hres]
  ring

/-- The p=13 example separates equal-weight ramification from collision.
The valuation of 13^N is handled independently of these unit residues. -/
theorem smooth_extra_factor (s : R) :
    branchJ 1 (1+s) = -s*(3+s)*(3+2*s) := by unfold branchJ; ring
end Ring

theorem branchI_deriv_a (a b : ℝ) : HasDerivAt (fun a => branchI a b) (2*a+b) a := by
  unfold branchI
  convert (((hasDerivAt_id a).pow 2).add ((hasDerivAt_id a).mul_const b)).add_const (b^2) using 1 <;> simp only [id_eq, Pi.mul_apply] <;> ring

theorem branchJ_deriv_a (a b : ℝ) :
    HasDerivAt (fun a => branchJ a b) (3*(2*a^2+2*a*b-b^2)) a := by
  unfold branchJ
  convert (((hasDerivAt_id a).sub_const b).mul
    (((hasDerivAt_id a).const_mul 2).add_const b)).mul
    ((hasDerivAt_id a).add_const (2*b)) using 1 <;> simp only [id_eq, Pi.mul_apply] <;> ring


theorem branchI_deriv_b (a b : ℝ) : HasDerivAt (fun b => branchI a b) (a+2*b) b := by
  unfold branchI
  convert (((hasDerivAt_id b).const_mul a).add ((hasDerivAt_id b).pow 2)).const_add (a^2) using 1 <;> (try ext x) <;> simp [id_eq] <;> ring

theorem branchJ_deriv_b (a b : ℝ) :
    HasDerivAt (fun b => branchJ a b) (3*(a^2-2*a*b-2*b^2)) b := by
  unfold branchJ
  convert (((hasDerivAt_id b).const_sub a).mul
    ((hasDerivAt_id b).const_add (2*a))).mul
    (((hasDerivAt_id b).const_mul 2).const_add a) using 1 <;> simp only [id_eq,Pi.mul_apply] <;> ring

def normalizedI (k : ℝ) := k^2-k+1
def normalizedJ (k : ℝ) := (k+1)*(k-2)*(2*k-1)
def coarseJ (k : ℝ) := 256*(normalizedI k)^3/(k^2*(1-k)^2)

theorem coarse_j_minus_1728 {k : ℝ} (h0 : k ≠ 0) (h1 : k ≠ 1) :
    coarseJ k-1728 = 64*(normalizedJ k)^2/(k^2*(1-k)^2) := by
  unfold coarseJ normalizedI normalizedJ
  have hsub : 1-k ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  field_simp [h0,hsub]
  <;> ring

theorem normalized_weighted_derivative (k : ℝ) :
    2*normalizedI k*(6*k^2-6*k-3)-3*normalizedJ k*(2*k-1) = 27*k*(k-1) := by
  unfold normalizedI normalizedJ
  ring

theorem coarse_ramification_count : 4+3+3 = 2*(6:ℕ)-2 := by norm_num


theorem coarse_j_deriv {k : ℝ} (h0 : k ≠ 0) (h1 : k ≠ 1) :
    HasDerivAt coarseJ (256*(normalizedI k)^2*normalizedJ k/(k^3*(k-1)^3)) k := by
  have hs : 1-k ≠ 0 := sub_ne_zero.mpr (Ne.symm h1)
  have hi : HasDerivAt normalizedI (2*k-1) k := by
    unfold normalizedI
    convert (((hasDerivAt_id k).pow 2).sub (hasDerivAt_id k)).add_const 1 using 1 <;> simp only [id_eq] <;> ring
  have hd := ((hi.pow 3).const_mul 256).div
    (((hasDerivAt_id k).pow 2).mul (((hasDerivAt_id k).const_sub 1).pow 2))
    (show k^2*(1-k)^2 ≠ 0 by exact mul_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ hs))
  convert hd using 1
  unfold normalizedI normalizedJ
  simp only [id_eq,Pi.pow_apply,Pi.mul_apply]
  field_simp [h0,hs,sub_ne_zero.mpr h1]
  <;> ring

end ArithCoh.Parshin.Ramification
