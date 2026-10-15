module

public import RequestProject.Archimedean.MellinZeta_Continuity
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Mellin/zeta — big-O bounds (PROVED)

`θ − h = O(e^{-ct})` at `∞` (from the proved exponential decay) and
`θ − h = O(t^{-1})` at `0` (from the proved `heat_leading_bound`).
These are the exact inputs to `mellinConvergent_of_isBigO_rpow_exp`.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace

namespace ArithCoh.Archimedean

section BigO

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}
  {D : VariationalEigenData emb B} {H : HeatTraceData D}

/-- `θ − h = O(e^{-ct})` at `∞`. -/
theorem thetaSubH_isBigO_atTop (W : WeylLowerBound D) :
    (thetaSubH H) =O[atTop] (fun t : ℝ => Real.exp (-(W.c * t))) := by
  obtain ⟨C₁, hC₁, hbd⟩ := thetaSubH_exp_decay W
  refine IsBigO.of_bound C₁ ?_
  filter_upwards [eventually_ge_atTop 1] with t ht
  have hnn : 0 ≤ H.theta t - H.kerDim := thetaSubH_nonneg (by linarith : (0:ℝ) < t)
  have e1 : ‖thetaSubH H t‖ = H.theta t - H.kerDim := by
    simp only [thetaSubH]
    norm_cast
    exact abs_of_nonneg hnn
  have e2 : ‖Real.exp (-(W.c * t))‖ = Real.exp (-(W.c * t)) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le]
  rw [e1, e2]
  exact hbd t ht

/-- `Ioc 0 1` is a punctured neighborhood of `0`. -/
theorem Ioc_mem_nhdsGT_zero : Set.Ioc (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := by
  rw [mem_nhdsGT_iff_exists_Ioc_subset]
  exact ⟨1, Set.mem_Ioi.mpr one_pos, Set.Subset.rfl⟩

/-- `θ − h = O(t^{-1})` at `0`. -/
theorem thetaSubH_isBigO_nhdsZero :
    (thetaSubH H) =O[𝓝[>] (0:ℝ)] (fun t : ℝ => t ^ (-(1:ℝ))) := by
  obtain ⟨C', hC', hbd⟩ := heat_leading_bound H
  refine IsBigO.of_bound C' ?_
  filter_upwards [Ioc_mem_nhdsGT_zero] with t ht
  have hnn : 0 ≤ H.theta t - H.kerDim := thetaSubH_nonneg ht.1
  have e1 : ‖thetaSubH H t‖ = H.theta t - H.kerDim := by
    simp only [thetaSubH]
    norm_cast
    exact abs_of_nonneg hnn
  have e2 : ‖(t ^ (-(1:ℝ)) : ℝ)‖ = t ^ (-(1:ℝ)) := by
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  rw [e1, e2]
  have hker : (0:ℝ) ≤ (H.kerDim : ℝ) := Nat.cast_nonneg _
  have hrpow : t ^ (-(1:ℝ)) = t⁻¹ := by rw [Real.rpow_neg_one]
  calc H.theta t - H.kerDim ≤ H.theta t := by linarith
    _ ≤ C' * t⁻¹ := hbd t ht.1 ht.2
    _ = C' * t ^ (-(1:ℝ)) := by rw [hrpow]

end BigO

end ArithCoh.Archimedean
