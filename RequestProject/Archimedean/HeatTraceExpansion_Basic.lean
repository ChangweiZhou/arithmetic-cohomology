module

public import RequestProject.Archimedean.HeatTraceExpansion_Defs

/-!
# Heat-trace expansion — integrability lemmas

The truncated local expansion is integrable (finite sum of integrable
coefficients); the heat kernel itself is integrable, by comparison with
the truncated expansion via the uniform remainder bound.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace ArithCoh.Archimedean

section BasicIntegrable

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}
  {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {D : VariationalEigenData emb B} {H : HeatTraceData D}

/-- The truncated local expansion as a function of `x`. -/
def mpPartial (K : HeatKernelMPData D H α μ) (N : ℕ) (t : ℝ) : α → ℝ :=
  fun x => t⁻¹ * ∑ k ∈ Finset.range N, K.u k x * t ^ k

/-- The truncated expansion is integrable (finite sum of scalings). -/
theorem mpPartial_integrable (K : HeatKernelMPData D H α μ) (N : ℕ) (t : ℝ) :
    Integrable (mpPartial K N t) μ := by
  apply Integrable.const_mul
  apply integrable_finset_sum _ fun k _ => Integrable.mul_const (K.u_int k) _

/-- The heat kernel is integrable for `0 < t ≤ 1`: it differs from the
integrable truncated expansion by a uniformly bounded remainder. -/
theorem heatKernel_integrable (K : HeatKernelMPData D H α μ)
    {t : ℝ} (ht : t ∈ Set.Ioc 0 1) :
    Integrable (K.K t) μ := by
  obtain ⟨C, hC, hbound⟩ := K.mp_uniform 1
  have hdiff : Integrable (fun x => K.K t x - mpPartial K 1 t x) μ := by
    apply Integrable.of_bound (K.K_aesm t ht.1 |>.sub ((mpPartial_integrable K 1 t).aestronglyMeasurable)) C
    filter_upwards with x
    rw [Real.norm_eq_abs]
    have h := hbound t ht x
    rw [Finset.sum_range_one, pow_zero, mul_one] at h
    simpa [mpPartial] using h
  have heq : K.K t = (fun x => K.K t x - mpPartial K 1 t x) + mpPartial K 1 t := by
    funext x; simp [mpPartial]
  rw [heq]; exact hdiff.add (mpPartial_integrable K 1 t)

end BasicIntegrable

end ArithCoh.Archimedean
