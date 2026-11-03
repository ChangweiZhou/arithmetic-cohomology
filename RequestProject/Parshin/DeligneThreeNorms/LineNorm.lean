import RequestProject.Parshin.PicardCanonicalPetri.Cancellation
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Complex.Basic

/-! Actual norm ratio of a complex line equivalence. No isometry follows
from an algebraic determinant-line identification. -/
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.DeligneThreeNorms
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

def lineNormRatio (e : E ≃ₗ[ℂ] ℂ) (φ : E ≃ₗ[ℂ] F) : ℝ :=
  ‖φ (e.symm 1)‖/‖e.symm 1‖

lemma frame_ne_zero (e : E ≃ₗ[ℂ] ℂ) : e.symm 1≠0 := by
  intro h
  have := congrArg e h
  simpa using this

lemma line_norm_ratio_positive (e : E ≃ₗ[ℂ] ℂ) (φ : E ≃ₗ[ℂ] F) :
    0<lineNormRatio e φ := by
  apply div_pos
  · apply norm_pos_iff.mpr
    exact (map_ne_zero_iff φ φ.injective).mpr (frame_ne_zero e)
  · exact norm_pos_iff.mpr (frame_ne_zero e)

/-- The ratio is intrinsic: every nonzero section computes the same value.
This does not identify arbitrary continuous scalar functions with metrics. -/
theorem line_norm_ratio_section (e : E ≃ₗ[ℂ] ℂ) (φ : E ≃ₗ[ℂ] F)
    (x : E) (hx : x≠0) : ‖φ x‖/‖x‖=lineNormRatio e φ := by
  have he : e x≠0 := (map_ne_zero_iff e e.injective).mpr hx
  rw [PicardCanonicalPetri.frame_reconstruct e x]
  rw [map_smul,norm_smul,norm_smul]
  unfold lineNormRatio
  have hn : ‖e x‖≠0 := norm_ne_zero_iff.mpr he
  have hf : ‖e.symm 1‖≠0 := norm_ne_zero_iff.mpr (frame_ne_zero e)
  field_simp

lemma line_norm_ratio_frame_independent (e f : E ≃ₗ[ℂ] ℂ) (φ : E ≃ₗ[ℂ] F) :
    lineNormRatio e φ=lineNormRatio f φ := by
  exact line_norm_ratio_section f φ (e.symm 1) (frame_ne_zero e)

lemma ratio_isometry_iff (e : E ≃ₗ[ℂ] ℂ) (φ : E ≃ₗ[ℂ] F) :
    lineNormRatio e φ=1 ↔ ∀ x,‖φ x‖=‖x‖ := by
  constructor
  · intro h x
    by_cases hx : x=0
    · simp [hx]
    · have hr := line_norm_ratio_section e φ x hx
      rw [h,div_eq_one_iff_eq (norm_ne_zero_iff.mpr hx)] at hr
      exact hr
  · intro h
    unfold lineNormRatio
    rw [h,div_self (norm_ne_zero_iff.mpr (frame_ne_zero e))]
end ArithCoh.Parshin.DeligneThreeNorms
