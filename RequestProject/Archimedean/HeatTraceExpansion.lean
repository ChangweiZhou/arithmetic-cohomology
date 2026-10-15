module

public import RequestProject.Archimedean.HeatTraceExpansion_Basic

/-!
# Heat-trace expansion — global small-time asymptotics (PROVED)

From the Minakshisundaram–Pleijel local data, the global heat trace
`θ(t) = Tr(e^{-tΔ})` satisfies, for every `N`,
  `|θ(t) − t⁻¹ Σ_{k<N} a_k t^k| ≤ C' t^{N-1}`, `0 < t ≤ 1`,
with `a_k = ∫_X u_k` and `C' = C_N · vol(X)`. The proof integrates the
uniform local remainder bound over the compact surface.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace ArithCoh.Archimedean

section GlobalExpansion

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}
  {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {D : VariationalEigenData emb B} {H : HeatTraceData D}

/-- Global small-time heat-trace expansion (PROVED): integrating the
uniform Minakshisundaram–Pleijel remainder over `X`. -/
theorem heat_expansion_global (K : HeatKernelMPData D H α μ) (N : ℕ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t : ℝ, t ∈ Set.Ioc 0 1 →
      |H.theta t - t⁻¹ * ∑ k ∈ Finset.range N, K.mpCoeff k * t ^ k|
        ≤ C' * t ^ ((N : ℝ) - 1) := by
  obtain ⟨C, hC, hbound⟩ := K.mp_uniform N
  refine ⟨C * (μ Set.univ).toReal, mul_nonneg hC (by positivity), fun t ht => ?_⟩
  have hKt : Integrable (K.K t) μ := heatKernel_integrable K ht
  have hPt : Integrable (mpPartial K N t) μ := mpPartial_integrable K N t
  have hsum : ∫ x, mpPartial K N t x ∂μ
      = t⁻¹ * ∑ k ∈ Finset.range N, K.mpCoeff k * t ^ k := by
    have e1 : ∀ x, mpPartial K N t x
        = ∑ k ∈ Finset.range N, (t⁻¹ * (K.u k x * t ^ k)) := fun x => by
      simp [mpPartial, Finset.mul_sum]
    simp_rw [e1]
    rw [integral_finset_sum _ (fun k _ => ((K.u_int k).mul_const _).const_mul _),
      Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    rw [integral_const_mul, integral_mul_const, HeatKernelMPData.mpCoeff]
  have hsub : H.theta t - t⁻¹ * ∑ k ∈ Finset.range N, K.mpCoeff k * t ^ k
      = ∫ x, (K.K t x - mpPartial K N t x) ∂μ := by
    rw [K.trace_eq t ht.1, ← hsum, ← integral_sub hKt hPt]
  rw [hsub, ← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_integral_norm _) ?_
  calc ∫ x, ‖K.K t x - mpPartial K N t x‖ ∂μ
      ≤ ∫ _, C * t ^ ((N : ℝ) - 1) ∂μ := by
        apply integral_mono_ae (hKt.sub hPt).norm (integrable_const _)
        filter_upwards with x
        rw [Real.norm_eq_abs]
        have h := hbound t ht x
        simpa [mpPartial] using h
    _ = (μ Set.univ).toReal * (C * t ^ ((N : ℝ) - 1)) := by
        rw [integral_const, smul_eq_mul, Measure.real_def]
    _ = C * (μ Set.univ).toReal * t ^ ((N : ℝ) - 1) := by ring

end GlobalExpansion

end ArithCoh.Archimedean
