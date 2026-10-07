module
public import RequestProject.Parshin.PrymMixed.Minors
public import RequestProject.Parshin.PrymBoundary.Fixed
public import RequestProject.Parshin.PrymOneNodeMetric.Census
set_option autoImplicit false
set_option maxHeartbeats 1000000
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.PrymOneNodeMetric
open PrymPair PrymBoundary
variable {R : Type*} [CommRing R]

/-- Ordered outer branches followed by the colliding labels t and zero in
the repository's standard eight-label order. -/
def oneNodeBranches (a t b₄ b₅ b₆ b₇ b₈ : R) : Fin 8 → R :=
  ![a,t,0,b₄,b₅,b₆,b₇,b₈]

/-- The manuscript's actual columns q,xq,x²q,G1,G2,y, in target order
1,x,x²,x³,x⁴,y. Column 4 is the only toric square in this selection. -/
def mixedProductMatrix (a t b₆ b₇ b₈ : R) : Matrix (Fin 6) (Fin 6) R :=
  jointMatrix a t (quartic t (rootsCubic b₆ b₇ b₈))
    (quartic a (rootsCubic b₆ b₇ b₈))

theorem mixedProductMatrix_det (a t b₆ b₇ b₈ : R) :
    (mixedProductMatrix a t b₆ b₇ b₈).det =
      (a-t)*(t-b₆)*(t-b₇)*(t-b₈)*(a-b₆)*(a-b₇)*(a-b₈) := by
  have hs (F G : Fin 5 → R) : coefficientMatrix a t F G = coefficientMatrix t a F G := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [coefficientMatrix] <;> ring
  rw [mixedProductMatrix,joint_determinant,hs,universal_split_determinant,
    cubic_factors,cubic_factors]
  ring

theorem oldProductMatrix_det (a t b₄ b₅ b₆ b₇ b₈ : R) :
    (branchMatrix (oneNodeBranches a t b₄ b₅ b₆ b₇ b₈)).det =
      (t-a)*t*(t-b₄)*(t-b₅)*(a-b₆)*(a-b₇)*(a-b₈) := by
  rw [seven_factor_determinant]
  simp [branchDet,oneNodeBranches]

/-- An actual unit at the central fiber follows from separated branch data. -/
theorem mixedProductMatrix_central_unit (a b₆ b₇ b₈ : R)
    (ha : IsUnit a) (h₆ : IsUnit b₆) (h₇ : IsUnit b₇) (h₈ : IsUnit b₈)
    (ha₆ : IsUnit (a-b₆)) (ha₇ : IsUnit (a-b₇)) (ha₈ : IsUnit (a-b₈)) :
    IsUnit (mixedProductMatrix a 0 b₆ b₇ b₈) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  rw [mixedProductMatrix_det]
  simpa using ((((((ha.mul h₆.neg).mul h₇.neg).mul h₈.neg).mul ha₆).mul ha₇).mul ha₈)

theorem mixedProductMatrix_central_surjective (a b₆ b₇ b₈ : R)
    (ha : IsUnit a) (h₆ : IsUnit b₆) (h₇ : IsUnit b₇) (h₈ : IsUnit b₈)
    (ha₆ : IsUnit (a-b₆)) (ha₇ : IsUnit (a-b₇)) (ha₈ : IsUnit (a-b₈)) :
    Function.Surjective (mixedProductMatrix a 0 b₆ b₇ b₈).mulVec :=
  Matrix.mulVec_surjective_iff_isUnit.mpr
    (mixedProductMatrix_central_unit a b₆ b₇ b₈ ha h₆ h₇ h₈ ha₆ ha₇ ha₈)

/-- The node row of all five bounded columns vanishes exactly at the limit. -/
theorem mixed_bounded_node_row (a b₆ b₇ b₈ : R) :
    ∀ j : Fin 6, j ≠ 4 → mixedProductMatrix a 0 b₆ b₇ b₈ 0 j = 0 := by
  intro j hj
  fin_cases j <;> simp [mixedProductMatrix,jointMatrix,quartic,rootsCubic] at hj ⊢

theorem mixed_toric_node_row (a b₆ b₇ b₈ : R) :
    mixedProductMatrix a 0 b₆ b₇ b₈ 0 4 = a*b₆*b₇*b₈ := by
  simp [mixedProductMatrix,jointMatrix,quartic,rootsCubic]
  ring

/-- Exact original-packet limiting image, rather than a numerical rank sample. -/
theorem old_central_image {K : Type*} [Field K] (a b₄ b₅ b₆ b₇ b₈ : K)
    (hsep : UnitAway (oneNodeBranches a 0 b₄ b₅ b₆ b₇ b₈) {1,2}) :
    LinearMap.range (branchMatrix (oneNodeBranches a 0 b₄ b₅ b₆ b₇ b₈)).mulVecLin =
      LinearMap.ker (evalLinear (0 : K)) := by
  exact closed_image_kernel _ hsep rfl

theorem old_central_rank {K : Type*} [Field K] (a b₄ b₅ b₆ b₇ b₈ : K)
    (hsep : UnitAway (oneNodeBranches a 0 b₄ b₅ b₆ b₇ b₈) {1,2}) :
    (branchMatrix (oneNodeBranches a 0 b₄ b₅ b₆ b₇ b₈)).rank = 5 :=
  closed_rank_five _ hsep rfl

/-- The leading residue contribution is independent of which toric factor
is chosen, provided its actual outer-factor decomposition is supplied. -/
theorem residue_contribution (h f g : ℂ) (hh : h ≠ 0) (hprod : h*f = g) :
    Complex.normSq f / (4*Real.pi / ‖h‖)^2 = Complex.normSq g / (16*Real.pi^2) := by
  rw [← hprod,Complex.normSq_mul]
  rw [← Complex.sq_norm h,← Complex.sq_norm f]
  have hn : ‖h‖ ≠ 0 := norm_ne_zero_iff.mpr hh
  have hp : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  field_simp
  ring

end ArithCoh.Parshin.PrymOneNodeMetric
