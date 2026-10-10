module

public import RequestProject.Archimedean.ChartSourceFrozenResidualTest
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! New actual chart consumer, 2026-10-10; requires fresh Lean validation.
The compact column equation is tested using the literal AH/H pairings.
Moving the spatial operator onto the fixed test controls its time integral
at zero by the genuine heat bound, without a Laplacian-domain assumption
on the evolving section. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}
  (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)

include hA hH in
/-- All scalar pairings used below are honest integrable weighted tests. -/
theorem integrable_chartAreaLine_test_pair (v u : 𝓓(Ω, ℂ)) :
    Integrable (fun x : ℂ => ((A x * H x : ℝ) : ℂ) * star (v x) * u x) := by
  have hAH : ContDiffOn ℝ ∞ (fun x => ((A x * H x : ℝ) : ℂ)) Ω :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hA.mul hH)
  have hi := integrable_test_conj_mul v
    (chartSmoothMultiplierTest (fun x => ((A x * H x : ℝ) : ℂ)) hAH u)
  apply hi.congr
  exact Filter.Eventually.of_forall fun x => by
    dsimp only
    rw [chartSmoothMultiplierTest_apply]
    ring

private theorem star_chart_integral (f : ℂ → ℂ) :
    star (∫ x, f x) = ∫ x, star (f x) := by
  simpa only [Complex.star_def] using (integral_conj (f := f)).symm

/-- Exact weighted integration by parts with the operator on the fixed
first-slot test. The convention is conjugate-linear in that first slot. -/
theorem chartWeightedDbar_test_pair_shift (v u : 𝓓(Ω, ℂ)) :
    (∫ x : ℂ, (H x : ℂ) * star (chartDbar Ω v x) * chartDbar Ω u x) =
      ∫ x : ℂ, ((A x * H x : ℝ) : ℂ) *
        star (chartWeightedDbarAdjointTest A H hA hH hApos hHpos (chartDbar Ω v) x) * u x := by
  have h := chartWeightedDbarAdjointTest_formalAdjoint A H hA hH hApos hHpos
    u (chartDbar Ω v)
  calc
    _ = star (∫ x : ℂ, (H x : ℂ) * star (chartDbar Ω u x) * chartDbar Ω v x) := by
      rw [star_chart_integral]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
        ring
    _ = star (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (u x) *
        chartWeightedDbarAdjointTest A H hA hH hApos hHpos (chartDbar Ω v) x) :=
      congrArg star h
    _ = _ := by
      rw [star_chart_integral]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal, starRingEnd_self_apply]
        ring

theorem chartSourceFrozenResidualTest_weak_pairing
    (θ χ v : 𝓓(Ω, ℂ)) (t : ℝ) (y : ℂ) :
    (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
      chartSourceFrozenResidualTest A H hA hH hApos hHpos θ χ t y x) =
      (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
        chartSourceFrozenTimeDerivativeTest A H θ χ t y x) +
      ∫ x : ℂ, (H x : ℂ) * star (chartDbar Ω v x) *
        chartDbar Ω (chartSourceFrozenHeatColumn A H θ χ t y) x := by
  let q := chartSourceFrozenHeatColumn A H θ χ t y
  have hi := integrable_chartAreaLine_test_pair A H hA hH v
    (chartSourceFrozenTimeDerivativeTest A H θ χ t y)
  have hj := integrable_chartAreaLine_test_pair A H hA hH v
    (chartWeightedDbarAdjointTest A H hA hH hApos hHpos (chartDbar Ω q))
  rw [chartWeightedDbarAdjointTest_formalAdjoint A H hA hH hApos hHpos v (chartDbar Ω q)]
  change (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
    (chartSourceFrozenTimeDerivativeTest A H θ χ t y x +
      chartWeightedDbarAdjointTest A H hA hH hApos hHpos (chartDbar Ω q) x)) = _
  simp_rw [mul_add]
  exact integral_add hi hj

/-- Literal scalar column equation in a form whose spatial term is bounded
using only the fixed smooth test and the heat column itself. -/
theorem chartSourceFrozenTimeDerivativeTest_weak_pairing
    (θ χ v : 𝓓(Ω, ℂ)) (t : ℝ) (y : ℂ) :
    (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
      chartSourceFrozenTimeDerivativeTest A H θ χ t y x) =
      (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
        chartSourceFrozenResidualTest A H hA hH hApos hHpos θ χ t y x) -
      ∫ x : ℂ, ((A x * H x : ℝ) : ℂ) *
        star (chartWeightedDbarAdjointTest A H hA hH hApos hHpos (chartDbar Ω v) x) *
        chartSourceFrozenHeatColumn A H θ χ t y x := by
  have h := chartSourceFrozenResidualTest_weak_pairing A H hA hH hApos hHpos θ χ v t y
  rw [chartWeightedDbar_test_pair_shift A H hA hH hApos hHpos] at h
  exact eq_sub_iff_add_eq.mpr h.symm

end ArithCoh.Archimedean
