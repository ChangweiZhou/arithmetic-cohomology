module

public import RequestProject.Jorgenson.Degeneration.PlumbingHolomorphic
public import RequestProject.Jorgenson.Degeneration.ConformalAtlasMetric
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.RingTheory.Complex

/-! # Native area invariance under the actual holomorphic metric atlas -/

@[expose] public noncomputable section
open Set Topology MeasureTheory
namespace ArithCoh.Jorgenson.Degeneration.Conformal

/-- The real determinant of the genuine complex derivative is its squared complex norm. -/
theorem complex_derivative_real_det (w : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).det = Complex.normSq w := by
  have he : ((ContinuousLinearMap.toSpanSingleton ℂ w).restrictScalars ℝ).toLinearMap =
      Algebra.lmul ℝ ℂ w := by
    ext z
    simp [mul_comm]
  change LinearMap.det _ = _
  rw [he, ← Algebra.norm_apply, Algebra.norm_complex_apply]

/-- Native conformal area agrees on the SAME atlas overlap, by the actual Jacobian theorem. -/
theorem AtlasMetric.area_coordinate_change
    {M ι : Type*} [TopologicalSpace M] {c : ι → OpenPartialHomeomorph M ℂ}
    (A : AtlasMetric c) (i j : ι) (s : Set ℂ) (hs : MeasurableSet s)
    (hsub : s ⊆ (transition c i j).source) :
    (∫⁻ z in (transition c i j) '' s, ENNReal.ofReal (A.weight j z)) =
      ∫⁻ z in s, ENNReal.ofReal (A.weight i z) := by
  let D : ℂ → ℂ →L[ℝ] ℂ := fun z =>
    (ContinuousLinearMap.toSpanSingleton ℂ (deriv (transition c i j) z)).restrictScalars ℝ
  have hd : ∀ z ∈ s, HasFDerivWithinAt (transition c i j) (D z) s z := by
    intro z hz
    exact ((transition_hasDerivAt c A.holomorphic i j (hsub hz)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hd
    ((transition c i j).injOn.mono hsub)]
  apply setLIntegral_congr_fun hs
  intro z hz
  dsimp only [D]
  rw [complex_derivative_real_det, abs_of_nonneg (Complex.normSq_nonneg _),
    ← ENNReal.ofReal_mul (Complex.normSq_nonneg _), ← A.transform i j z (hsub hz)]

end ArithCoh.Jorgenson.Degeneration.Conformal
