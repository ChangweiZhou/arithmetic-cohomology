module

public import RequestProject.Archimedean.ChartFrozenWeakTimeDerivative
public import RequestProject.Archimedean.ChartCompactScalarGaussianFubini

/-! New actual compact-source scalar weak equation, 2026-10-10.
The proof derives absolute spatial integrability, applies Fubini, and
integrates the genuine compact column identity. No weak equation,
regularity of the evolving section, or interchange identity is assumed. -/

@[expose] public noncomputable section

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions

namespace ArithCoh.Archimedean

variable {Ω : Opens ℂ}

private def testedFrozenWeight (A H : ℂ → ℝ) (θ v : 𝓓(Ω, ℂ)) (x : ℂ) : ℂ :=
  (θ x * ((A x * H x : ℝ) : ℂ)) * star (v x)

private theorem testedFrozenWeight_continuous
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (θ v : 𝓓(Ω, ℂ)) : Continuous (testedFrozenWeight A H θ v) := by
  have hAH : ContDiffOn ℝ ∞ (fun x => ((A x * H x : ℝ) : ℂ)) Ω :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hA.mul hH)
  exact (chartCutoffSection_contDiff θ hAH).continuous.mul (continuous_star.comp v.contDiff.continuous)

private theorem testedFrozenWeight_compact (A H : ℂ → ℝ) (θ v : 𝓓(Ω, ℂ)) :
    HasCompactSupport (testedFrozenWeight A H θ v) := θ.hasCompactSupport.mul_right.mul_right

variable (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
  (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
  {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f Ω) (θ χ v : 𝓓(Ω, ℂ))

include hA hH hApos hHpos hf

/-- Absolute spatial product integrability of the genuine AH-tested column. -/
theorem integrable_chartSourceFrozenHeatColumn_tested (t : ℝ) :
    Integrable (fun p : ℂ × ℂ => ((A p.1 * H p.1 : ℝ) : ℂ) * star (v p.1) *
      chartSourceFrozenHeatColumn A H θ χ t p.2 p.1 * f p.2) := by
  have hi := integrable_chartCompactSourceFrozenScalarDensity hA hApos hf
    (testedFrozenWeight_continuous A H hA hH θ v) (testedFrozenWeight_compact A H θ v) χ t
  apply hi.congr
  exact Filter.Eventually.of_forall fun p => by
    dsimp only
    rw [chartSourceFrozenHeatColumn_apply A H hApos hHpos θ χ t p.1 p.2]
    dsimp only [testedFrozenWeight]
    ring

/-- Absolute spatial product integrability of the actual tested time column. -/
theorem integrable_chartSourceFrozenTimeColumn_tested {t : ℝ} (ht : 0 < t) :
    Integrable (fun p : ℂ × ℂ => ((A p.1 * H p.1 : ℝ) : ℂ) * star (v p.1) *
      chartSourceFrozenTimeDerivativeTest A H θ χ t p.2 p.1 * f p.2) := by
  have hi := integrable_chartCompactSourceFrozenScalarTimeDensity hA hApos hf
    (testedFrozenWeight_continuous A H hA hH θ v) (testedFrozenWeight_compact A H θ v) χ t
  apply hi.congr
  exact Filter.Eventually.of_forall fun p => by
    dsimp only
    rw [chartSourceFrozenTimeDerivativeTest_eq_gaussian A H hApos hHpos θ χ ht p.1 p.2]
    dsimp only [testedFrozenWeight]
    ring

/-- Literal positive-time scalar residual equation after source integration.
The Laplacian acts on the fixed compact test, so its endpoint time integral
can be controlled by the genuine heat bound. -/
theorem chartSourceFrozenHeatColumn_tested_weak_equation {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ : ℝ => ∫ p : ℂ × ℂ,
      ((A p.1 * H p.1 : ℝ) : ℂ) * star (v p.1) *
        chartSourceFrozenHeatColumn A H θ χ τ p.2 p.1 * f p.2)
      ((∫ y : ℂ, (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
          chartSourceFrozenResidualTest A H hA hH hApos hHpos θ χ t y x) * f y) -
       ∫ y : ℂ, (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) *
          star (chartWeightedDbarAdjointTest A H hA hH hApos hHpos (chartDbar Ω v) x) *
          chartSourceFrozenHeatColumn A H θ χ t y x) * f y) t := by
  let Lv := chartWeightedDbarAdjointTest A H hA hH hApos hHpos (chartDbar Ω v)
  let T : ℂ → ℂ := fun y => (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
    chartSourceFrozenTimeDerivativeTest A H θ χ t y x) * f y
  let Q : ℂ → ℂ := fun y => (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (Lv x) *
    chartSourceFrozenHeatColumn A H θ χ t y x) * f y
  let E : ℂ → ℂ := fun y => (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
    chartSourceFrozenResidualTest A H hA hH hApos hHpos θ χ t y x) * f y
  have hTprod := integrable_chartSourceFrozenTimeColumn_tested A H hA hH hApos hHpos hf θ χ v ht
  have hQprod := integrable_chartSourceFrozenHeatColumn_tested A H hA hH hApos hHpos hf θ χ Lv t
  have hTi : Integrable T := by
    simpa only [T, integral_mul_const] using hTprod.integral_prod_right
  have hQi : Integrable Q := by
    simpa only [Q, integral_mul_const] using hQprod.integral_prod_right
  have heq (y : ℂ) : T y = E y - Q y := by
    have h := chartSourceFrozenTimeDerivativeTest_weak_pairing
      A H hA hH hApos hHpos θ χ v t y
    dsimp only [T, E, Q, Lv]
    rw [h, sub_mul]
  have hEi : Integrable E := (hTi.add hQi).congr
    (Filter.Eventually.of_forall fun y => by
      change T y + Q y = E y
      rw [heq y]
      ring)
  have hv : (∫ p : ℂ × ℂ, ((A p.1 * H p.1 : ℝ) : ℂ) * star (v p.1) *
      chartSourceFrozenTimeDerivativeTest A H θ χ t p.2 p.1 * f p.2) =
      (∫ y, E y) - ∫ y, Q y := by
    calc
      _ = ∫ y : ℂ, ∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
          chartSourceFrozenTimeDerivativeTest A H θ χ t y x * f y :=
        integral_prod_symm _ hTprod
      _ = _ := by
        simp_rw [integral_mul_const]
        change (∫ y, T y) = _
        simp_rw [heq]
        exact integral_sub hEi hQi
  have hd := chartSourceFrozenHeatColumn_tested_hasDerivAt
    A H hA hH hApos hHpos hf θ χ v ht
  rw [hv] at hd
  exact hd

end ArithCoh.Archimedean
