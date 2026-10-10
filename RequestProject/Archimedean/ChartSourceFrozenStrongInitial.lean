module

public import RequestProject.Archimedean.ChartSourceFrozenSchurInitial
public import RequestProject.Archimedean.ChartL2CutoffMultiplier
public import RequestProject.Archimedean.HeatUniformStrongLimit
public import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! The actual frozen operator converges strongly on every plane L2 input
to multiplication by its target and source cutoffs. In particular, target
ψ² and source ψ give multiplication by ψ³ on an unrestricted array. -/

@[expose] public noncomputable section

open Set MeasureTheory Filter TopologicalSpace
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean

theorem tendsto_chartSourceFrozenOperatorTotal {Ω : Opens ℂ}
    (A : ℂ → ℝ) (hA : ContDiffOn ℝ ∞ A Ω) (hApos : ∀ x ∈ Ω, 0 < A x)
    (ψ χ : 𝓓(Ω, ℝ)) (hψ : ∀ x, ‖ψ x‖ ≤ 1) (hχ : ∀ y, ‖χ y‖ ≤ 1)
    (f : Lp ℂ 2 (volume : Measure ℂ)) :
    Tendsto (fun t => chartSourceFrozenOperatorTotal A hA hApos ψ χ hψ hχ t f)
      (𝓝[>] 0) (𝓝 (chartCutoffL2Multiplier ψ χ hψ hχ f)) := by
  let S : Set (Lp ℂ 2 (volume : Measure ℂ)) :=
    Lp.boundedContinuousFunction ℂ 2 (volume : Measure ℂ)
  have hS : Dense S := Lp.boundedContinuousFunction_dense ℂ (volume : Measure ℂ) (by norm_num)
  have hb (t : ℝ) : ‖chartSourceFrozenOperatorTotal A hA hApos ψ χ hψ hχ t‖ ≤
      chartSourceFrozenSchurConstant A hA hApos ψ χ hψ hχ := by
    by_cases ht : 0 < t
    · rw [chartSourceFrozenOperatorTotal_pos A hA hApos ψ χ hψ hχ ht]
      exact chartSourceFrozenOperator_norm_le A hA hApos ψ χ hψ hχ t ht
    · simp only [chartSourceFrozenOperatorTotal, dif_neg ht, norm_zero]
      exact (chartSourceFrozenSchurConstant_pos A hA hApos ψ χ hψ hχ).le
  apply tendsto_uniformlyBoundedOperators_of_dense
    (chartSourceFrozenOperatorTotal A hA hApos ψ χ hψ hχ)
    (chartCutoffL2Multiplier ψ χ hψ hχ) (𝓝[>] 0) S hS
    (chartSourceFrozenSchurConstant A hA hApos ψ χ hψ hχ) hb ?_ f
  intro u hu
  obtain ⟨g, hgu⟩ := Lp.mem_boundedContinuousFunction_iff.mp hu
  have hug : (u : ℂ → ℂ) =ᵐ[volume] g := by
    change ((u : ℂ →ₘ[volume] ℂ) : ℂ → ℂ) =ᵐ[volume] g
    rw [← hgu]
    exact g.toContinuousMap.coeFn_toAEEqFun volume
  apply tendsto_chartSourceFrozenOperatorTotal_initial_continuous A hA hApos ψ χ hψ hχ
    u (chartCutoffL2Multiplier ψ χ hψ hχ u) g g.continuous.continuousOn hug
  filter_upwards [chartCutoffL2Multiplier_ae_eq ψ χ hψ hχ u, hug] with x hx hux
  rw [hx, hux]

end ArithCoh.Archimedean
