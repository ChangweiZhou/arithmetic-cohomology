import RequestProject.Parshin.PrymCommonCover.Characters
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Pulled-back L2 normalization for every positive cover degree. Covering
integration is the raw Gram identity; the normalized isometry is derived.
No intrinsic Arakelov or Quillen metric identification is asserted. -/

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymCommonCover

variable {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]

/-- The scalar is the inverse square root of the actual positive degree. -/
def coverL2Scalar (d : ℝ) : ℂ := ((Real.sqrt d : ℝ) : ℂ)⁻¹

theorem coverL2Scalar_normalization (d : ℝ) (hd : 0 < d) :
    star (coverL2Scalar d) * coverL2Scalar d * (d : ℂ) = 1 := by
  have hs : ((Real.sqrt d : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hd)
  have hsq : (((Real.sqrt d : ℝ) : ℂ)) ^ 2 = (d : ℂ) := by
    exact_mod_cast Real.sq_sqrt hd.le
  simp only [coverL2Scalar, map_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← hsq]
  field_simp

/-- Standard covering integration implies an actual isometry after the
explicit normalization, for every positive degree. -/
theorem normalized_cover_inner (d : ℝ) (hd : 0 < d) (p : V →ₗ[ℂ] W)
    (hL2 : ∀ x y, inner ℂ (p x) (p y) = (d : ℂ) * inner ℂ x y) (x y : V) :
    inner ℂ ((coverL2Scalar d • p) x) ((coverL2Scalar d • p) y) =
      inner ℂ x y := by
  simp only [LinearMap.smul_apply, inner_smul_left, inner_smul_right, hL2]
  calc
    coverL2Scalar d * (star (coverL2Scalar d) * ((d : ℂ) * inner ℂ x y)) =
        (star (coverL2Scalar d) * coverL2Scalar d * (d : ℂ)) * inner ℂ x y := by ring
    _ = inner ℂ x y := by rw [coverL2Scalar_normalization d hd, one_mul]

def normalized_cover_isometry (d : ℝ) (hd : 0 < d) (p : V →ₗ[ℂ] W)
    (hL2 : ∀ x y, inner ℂ (p x) (p y) = (d : ℂ) * inner ℂ x y) : V →ₗᵢ[ℂ] W :=
  (coverL2Scalar d • p).isometryOfInner (normalized_cover_inner d hd p hL2)

/-- Onto the actual target sector, the normalized map is a genuine L2
isometric equivalence. Surjectivity is the raw geometric sector comparison. -/
def normalized_cover_unitary (d : ℝ) (hd : 0 < d) (p : V →ₗ[ℂ] W)
    (hL2 : ∀ x y, inner ℂ (p x) (p y) = (d : ℂ) * inner ℂ x y)
    (hp : Function.Surjective p) : V ≃ₗᵢ[ℂ] W :=
  LinearIsometryEquiv.ofSurjective (normalized_cover_isometry d hd p hL2) (by
    have ha : coverL2Scalar d ≠ 0 := by
      unfold coverL2Scalar
      apply inv_ne_zero
      exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr hd)
    intro y
    obtain ⟨x, hx⟩ := hp ((coverL2Scalar d)⁻¹ • y)
    refine ⟨x, ?_⟩
    change coverL2Scalar d • p x = y
    rw [hx, smul_smul, mul_inv_cancel₀ ha, one_smul])

theorem coverL2Scalar_degree64 : coverL2Scalar 64 = (1 / 8 : ℂ) := by
  norm_num [coverL2Scalar, Real.sqrt_eq_iff_eq_sq]

end ArithCoh.Parshin.PrymCommonCover
