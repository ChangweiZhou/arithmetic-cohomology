import RequestProject.RelativeCanonical.GeometricComplexPointFibre
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Hermitian structure on the original point-pullback carrier from a genuine
linear coordinate and a positive frame coefficient. The Cartier application
must supply both from its original section and Green coefficient. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
namespace ArithCoh.RelativeCanonical

/-- This keeps the original point-pullback carrier and scalar action. -/
def geometricFibreWeightedHermitianCore {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (c : GeometricComplexPointFibre F p ≃ₗ[ℂ] ℂ) (H : ℝ) (hH : 0 < H) :
    InnerProductSpace.Core ℂ (GeometricComplexPointFibre F p) where
  inner x y := inner ℂ (c x / (H : ℂ)) (c y / (H : ℂ))
  conj_inner_symm x y := inner_conj_symm _ _
  re_inner_nonneg x := inner_self_nonneg
  add_left x y z := by simp only [map_add, add_div, inner_add_left]
  smul_left x y r := by
    simp only [map_smul, smul_eq_mul, mul_div_assoc]
    exact inner_smul_left _ _ _
  definite x hx := by
    have h : c x / (H : ℂ) = 0 := inner_self_eq_zero.mp hx
    have hc : c x = 0 := (div_eq_zero_iff.mp h).resolve_right
      (Complex.ofReal_ne_zero.mpr (ne_of_gt hH))
    exact c.injective (by simpa only [map_zero] using hc)

/-- The induced norm is the literal reciprocal-coefficient frame norm. -/
theorem geometricFibreWeightedHermitianCore_norm {X : Scheme.{0}} (F : X.Modules)
    (p : Spec (CommRingCat.of ℂ) ⟶ X)
    (c : GeometricComplexPointFibre F p ≃ₗ[ℂ] ℂ) (H : ℝ) (hH : 0 < H)
    (x : GeometricComplexPointFibre F p) :
    letI := geometricFibreWeightedHermitianCore F p c H hH
    letI : NormedAddCommGroup (GeometricComplexPointFibre F p) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
    ‖x‖ = ‖c x‖ / H := by
  letI := geometricFibreWeightedHermitianCore F p c H hH
  letI : NormedAddCommGroup (GeometricComplexPointFibre F p) :=
    InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  change Real.sqrt ((inner ℂ (c x / (H : ℂ)) (c x / (H : ℂ))).re) = ‖c x‖ / H
  have hi : (inner ℂ (c x / (H : ℂ)) (c x / (H : ℂ))).re =
      ‖c x / (H : ℂ)‖ ^ 2 := by
    simpa only [RCLike.re_to_complex] using
      (inner_self_eq_norm_sq (𝕜 := ℂ) (c x / (H : ℂ)))
  rw [hi, Real.sqrt_sq (norm_nonneg _), norm_div,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]

end ArithCoh.RelativeCanonical
