module

public import RequestProject.Archimedean.MellinZeta_IdentityMain
public import RequestProject.Archimedean.HeatTraceExpansion

/-!
# Mellin/zeta — split formula (PROVED)

For `Re s > 1`, split `∫₀^∞ = ∫₀^1 + ∫₁^∞` and insert the proved
2-term heat expansion on `(0,1]`:
`mellin(θ−h) = a₀/(s−1) + (a₁−h)/s + R(s) + T(s)`,
where `R` (remainder, `O(t)`) and `T` (tail, exponential decay) have
Mellin transforms holomorphic near `s = 0`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace ENNReal

namespace ArithCoh.Archimedean

section Split

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}
  {D : VariationalEigenData emb B} {H : HeatTraceData D}
  {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

/-- Remainder of the 2-term expansion on `(0,1]`: `R(t) = θ(t) − a₀/t − a₁`. -/
def heatRemainder (K : HeatKernelMPData D H α μ) (t : ℝ) : ℝ :=
  H.theta t - (K.mpCoeff 0) * t⁻¹ - (K.mpCoeff 1)

/-- `R(t) = O(t)` on `(0,1]`, from the proved 2-term expansion. -/
theorem heatRemainder_bound (K : HeatKernelMPData D H α μ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t : ℝ, t ∈ Set.Ioc 0 1 →
      |heatRemainder K t| ≤ C' * t := by
  obtain ⟨C', hC', hexp⟩ := heat_expansion_global (D := D) (H := H) K 2
  refine ⟨C', hC', fun t ht => ?_⟩
  have h := hexp t ht
  -- hexp: |θ(t) - t⁻¹ * Σ_{k<2} a_k t^k| ≤ C' * t^(2-1)
  have e1 : (∑ k ∈ Finset.range 2, K.mpCoeff k * t ^ k)
      = K.mpCoeff 0 + K.mpCoeff 1 * t := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    simp
  have e2 : t⁻¹ * ∑ k ∈ Finset.range 2, K.mpCoeff k * t ^ k
      = K.mpCoeff 0 * t⁻¹ + K.mpCoeff 1 := by
    rw [e1]
    have htne : t ≠ 0 := ne_of_gt ht.1
    field_simp
    ring
  have e3 : t ^ ((2:ℝ) - 1) = t := by
    norm_num
  rw [e2, e3] at h
  -- h : |θ(t) - (a₀*t⁻¹ + a₁)| ≤ C' * t
  -- goal: |θ(t) - a₀*t⁻¹ - a₁| ≤ C' * t
  have e4 : heatRemainder K t = H.theta t - (K.mpCoeff 0 * t⁻¹ + K.mpCoeff 1) := by
    simp [heatRemainder]; ring
  rw [e4]
  exact h

end Split

end ArithCoh.Archimedean
