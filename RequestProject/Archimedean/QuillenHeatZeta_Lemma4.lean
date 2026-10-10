module

public import RequestProject.Archimedean.QuillenHeatZeta_Lemma3
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Lemma 4: heat expansion, zeta data, analytic torsion
HeatTraceData with PROVED O(1/t) bound; ZetaRegularizedData;
analyticTorsionLog and zetaDeterminant with proved properties.
-/

@[expose] public noncomputable section

open Filter Topology
open scoped RealInnerProductSpace

namespace ArithCoh.Archimedean

section HeatZeta

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}

/-- Heat-trace data (named analytic input): the heat trace
`θ(t) = Tr(e^{-tΔ})` of the Dolbeault Laplacian on the closed surface,
with its small-time Seeley–DeWitt asymptotic
`θ(t) ~ t⁻¹ Σ a_k t^k` in error-bound form. -/
structure HeatTraceData (D : VariationalEigenData emb B) where
  theta : ℝ → ℝ
  seelyDeWitt : ℕ → ℝ
  kerDim : ℕ
  heat_asymptotic : ∀ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
    |theta t - t⁻¹ * ∑ k ∈ Finset.range N, seelyDeWitt k * t ^ k|
      ≤ C * t ^ ((N : ℤ) - 1)
  heat_trace_nonneg : ∀ t : ℝ, 0 < t → 0 ≤ theta t
  theta_eq_tsum : ∀ t : ℝ, 0 < t →
    theta t = kerDim + ∑' n, Real.exp (-t * D.eigval (n + 1))

/-- The `O(1/t)` leading bound (PROVED) from the `N = 1` asymptotic. -/
theorem heat_leading_bound {D : VariationalEigenData emb B} (H : HeatTraceData D) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → H.theta t ≤ C' * t⁻¹ := by
  obtain ⟨C, hC, hbound⟩ := H.heat_asymptotic 1
  refine ⟨|H.seelyDeWitt 0| + C, by positivity, fun t ht0 ht1 => ?_⟩
  have h := hbound t ht0 ht1
  rw [Finset.sum_range_one, pow_zero, mul_one] at h
  simp only [Nat.cast_one, sub_self, zpow_zero, mul_one] at h
  have h1 : H.theta t - t⁻¹ * H.seelyDeWitt 0 ≤ C := (abs_le.mp h).2
  have htinv_ge : (1:ℝ) ≤ t⁻¹ := by
    have h2 := (inv_le_inv₀ (by norm_num : (0:ℝ) < 1) ht0).mpr ht1
    simpa using h2
  calc H.theta t ≤ t⁻¹ * H.seelyDeWitt 0 + C := by linarith
    _ ≤ t⁻¹ * |H.seelyDeWitt 0| + C := by
        have hle : t⁻¹ * H.seelyDeWitt 0 ≤ t⁻¹ * |H.seelyDeWitt 0| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (inv_pos.mpr ht0).le
        linarith
    _ ≤ (|H.seelyDeWitt 0| + C) * t⁻¹ := by
        rw [add_mul]
        apply add_le_add _ _
        · rw [mul_comm]
        · calc C = C * 1 := by ring
            _ ≤ C * t⁻¹ := mul_le_mul_of_nonneg_left htinv_ge hC

/-- Zeta-regularized data (named analytic input): the meromorphically
continued spectral zeta, with the pole structure coming from the heat
expansion (pole at `s = 1` with residue `a_0`) and the value
`ζ(0) = a_2 − h`. -/
structure ZetaRegularizedData {D : VariationalEigenData emb B} (W : WeylLowerBound D)
    (H : HeatTraceData D) where
  zeta : ℂ → ℂ
  zeta_eq_tsum : ∀ s : ℂ, 1 < s.re →
    zeta s = ∑' n, (((D.eigval (n + 1) : ℂ)) ^ (-s))
  zeta_diff_zero : DifferentiableAt ℂ zeta 0
  zeta_zero_eq : zeta 0 = H.seelyDeWitt 2 - H.kerDim
  zeta_pole_one : Tendsto (fun s => (s - 1) * zeta s) (𝓝[≠] 1) (𝓝 (H.seelyDeWitt 0))

/-- Analytic torsion log (PROVED definition):
`½(ζ'_0(0) − ζ'_1(0))` for the two Dolbeault degrees. -/
def analyticTorsionLog {D : VariationalEigenData emb B} {W : WeylLowerBound D}
    {H : HeatTraceData D} (Z0 Z1 : ZetaRegularizedData W H) : ℝ :=
  ((deriv Z0.zeta 0).re - (deriv Z1.zeta 0).re) / 2

/-- The zeta-regularized determinant `det Δ = exp(−ζ'(0))`. -/
def zetaDeterminant {D : VariationalEigenData emb B} {W : WeylLowerBound D}
    {H : HeatTraceData D} (Z : ZetaRegularizedData W H) : ℝ :=
  Real.exp (-(deriv Z.zeta 0).re)

/-- Positivity of the zeta-determinant (PROVED). -/
theorem zetaDeterminant_pos {D : VariationalEigenData emb B} {W : WeylLowerBound D}
    {H : HeatTraceData D} (Z : ZetaRegularizedData W H) :
    0 < zetaDeterminant Z :=
  Real.exp_pos _

/-- Log of the zeta-determinant (PROVED). -/
theorem zetaDeterminant_log {D : VariationalEigenData emb B} {W : WeylLowerBound D}
    {H : HeatTraceData D} (Z : ZetaRegularizedData W H) :
    Real.log (zetaDeterminant Z) = -(deriv Z.zeta 0).re :=
  Real.log_exp _

end HeatZeta

end ArithCoh.Archimedean