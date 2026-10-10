module

public import RequestProject.Archimedean.ChartSourceFrozenSmoothTime
public import RequestProject.Archimedean.ChartCompactResidualSmoothTime
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! New actual compact-chart integrated heat equation, 2026-10-10.
The literal positive-time column equation is integrated by endpoint FTC.
The initial value and both time-integrability facts are obtained from the
constructed Gaussian/residual operators. No scalar limit, weak equation,
Fubini identity or regularity of an evolving section is assumed. -/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

/-- The integrated actual AH-tested heat equation with its true two-cutoff
initial multiplier. For target ψ² and source ψ the initial factor is ψ³. -/
theorem chartSourceFrozen_integrated_test_equation {Ω : Opens ℂ}
    (A H : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ x ∈ Ω, 0 < A x) (hHpos : ∀ x ∈ Ω, 0 < H x)
    (ψ χ : 𝓓(Ω, ℝ)) (hψ : ∀ x, ‖ψ x‖ ≤ 1) (hχ : ∀ y, ‖χ y‖ ≤ 1)
    (v f : 𝓓(Ω, ℂ)) {t : ℝ} (ht : 0 < t) :
    (∫ p : ℂ × ℂ, ((A p.1 * H p.1 : ℝ) : ℂ) * star (v p.1) *
      chartSourceFrozenHeatColumn A H (postcompComplex ψ) (postcompComplex χ) t p.2 p.1 * f p.2) =
    (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) * ((ψ x : ℂ) * (χ x : ℂ) * f x)) +
      ∫ s in (0 : ℝ)..t,
        ((∫ y : ℂ, (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
          chartSourceFrozenResidualTest A H hA hH hApos hHpos
            (postcompComplex ψ) (postcompComplex χ) s y x) * f y) -
         ∫ y : ℂ, (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) *
          star (chartWeightedDbarAdjointTest A H hA hH hApos hHpos (chartDbar Ω v) x) *
          chartSourceFrozenHeatColumn A H (postcompComplex ψ) (postcompComplex χ) s y x) * f y) := by
  let Lv := chartWeightedDbarAdjointTest A H hA hH hApos hHpos (chartDbar Ω v)
  let q : ℝ → ℂ := fun s => ∫ p : ℂ × ℂ, ((A p.1 * H p.1 : ℝ) : ℂ) * star (v p.1) *
    chartSourceFrozenHeatColumn A H (postcompComplex ψ) (postcompComplex χ) s p.2 p.1 * f p.2
  let e : ℝ → ℂ := fun s => ∫ y : ℂ, (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
    chartSourceFrozenResidualTest A H hA hH hApos hHpos
      (postcompComplex ψ) (postcompComplex χ) s y x) * f y
  let b : ℝ → ℂ := fun s => ∫ y : ℂ, (∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (Lv x) *
    chartSourceFrozenHeatColumn A H (postcompComplex ψ) (postcompComplex χ) s y x) * f y
  let q₀ : ℂ := ∫ x : ℂ, ((A x * H x : ℝ) : ℂ) * star (v x) *
    ((ψ x : ℂ) * (χ x : ℂ) * f x)
  have hχc : ∀ y, ‖postcompComplex χ y‖ ≤ 1 := fun y => by
    simpa only [postcompComplex_norm] using hχ y
  have he : IntegrableOn e (Ioo 0 t) :=
    chartCompactResidual_columns_tested_integrableOn_smooth A H hA hH hApos hHpos
      (postcompComplex ψ) (postcompComplex χ) v f hχc ht
  have hb : IntegrableOn b (Ioo 0 t) :=
    chartSourceFrozen_columns_tested_integrableOn_smooth A H hA hH hApos hHpos
      ψ χ hψ hχ Lv f ht
  have hi : IntervalIntegrable (fun s => e s - b s) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le ht.le).mpr (he.sub hb)
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt q (e s - b s) s :=
    chartSourceFrozenHeatColumn_tested_weak_equation A H hA hH hApos hHpos
      f.contDiff.contDiffOn (postcompComplex ψ) (postcompComplex χ) v hs
  have hzero : Tendsto q (𝓝[>] 0) (𝓝 q₀) :=
    tendsto_chartSourceFrozenSmoothScalar_initial A H hA hH hApos hHpos
      ψ χ hψ hχ v f
  have hright : Tendsto q (𝓝[<] t) (𝓝 (q t)) :=
    (hd t ht).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht
    (fun s hs => hd s hs.1) hi hzero hright
  change q t = q₀ + ∫ s in (0 : ℝ)..t, e s - b s
  exact (sub_eq_iff_eq_add.mp hFTC.symm).trans (add_comm _ _)

end ArithCoh.Archimedean
