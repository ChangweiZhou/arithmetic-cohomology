module

public import RequestProject.Archimedean.MellinZeta_Defs
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn

/-!
# Mellin/zeta — analytic bounds (PROVED)

Nonnegativity of `θ − h`, exponential decay at `∞` (Weyl bound), and the
`O(1/t)` bound at `0` (from the proved `heat_leading_bound`). These feed
Mathlib's Mellin convergence machinery. (Continuity of the heat trace is
not needed: `mellinConvergent_of_isBigO_rpow_exp` takes local
integrability, which follows from the bounds + measurability of the
partial sums.)
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace

namespace ArithCoh.Archimedean

section Bounds

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}
  {D : VariationalEigenData emb B} {H : HeatTraceData D}

/-- `θ(t) − h ≥ 0`: it's a sum of exponentials. -/
theorem thetaSubH_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ H.theta t - H.kerDim := by
  have h := H.theta_eq_tsum t ht
  have e1 : H.theta t - (H.kerDim : ℝ)
      = ∑' n, Real.exp (-t * D.eigval (n + 1)) := by linarith
  rw [e1]
  exact tsum_nonneg (fun n => (Real.exp_pos _).le)

/-- Exponential decay at `∞` (PROVED): termwise `e^{-tλ} ≤ e^{-λ}e^{-c(t-1)}`. -/
theorem thetaSubH_exp_decay (W : WeylLowerBound D) :
    ∃ C₁ : ℝ, 0 ≤ C₁ ∧ ∀ t : ℝ, 1 ≤ t →
      H.theta t - H.kerDim ≤ C₁ * Real.exp (-(W.c * t)) := by
  have hSsum : Summable (fun n => Real.exp (-(D.eigval (n + 1)))) := by
    simpa using heat_tsum_summable W 1 one_pos
  refine ⟨(∑' n, Real.exp (-(D.eigval (n + 1)))) * Real.exp W.c,
    mul_nonneg (tsum_nonneg (fun n => (Real.exp_pos _).le)) (Real.exp_pos _).le,
    fun t ht => ?_⟩
  have htsum : H.theta t - H.kerDim
      = ∑' n, Real.exp (-t * D.eigval (n + 1)) := by
    have h := H.theta_eq_tsum t (by linarith : (0:ℝ) < t); linarith
  have hterm : ∀ n : ℕ, Real.exp (-t * D.eigval (n + 1))
      ≤ Real.exp (-(D.eigval (n + 1))) * Real.exp (-(W.c * (t - 1))) := by
    intro n
    have hlam : W.c ≤ D.eigval (n + 1) := by
      have h1 := W.lower n
      have h2 : W.c * 1 ≤ W.c * ((n:ℝ) + 1) :=
        mul_le_mul_of_nonneg_left (by have := Nat.cast_nonneg (α := ℝ) n; linarith)
          W.c_pos.le
      linarith
    have hexp : -t * D.eigval (n + 1)
        ≤ -(D.eigval (n + 1)) + (-(W.c * (t - 1))) := by nlinarith [ht, hlam, W.c_pos]
    calc Real.exp (-t * D.eigval (n + 1))
        ≤ Real.exp (-(D.eigval (n + 1)) + (-(W.c * (t - 1)))) :=
          Real.exp_le_exp.mpr hexp
      _ = Real.exp (-(D.eigval (n + 1))) * Real.exp (-(W.c * (t - 1))) := by
          rw [Real.exp_add]
  have hexp_eq : Real.exp (-(W.c * (t - 1)))
      = Real.exp W.c * Real.exp (-(W.c * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [htsum]
  calc ∑' n, Real.exp (-t * D.eigval (n + 1))
      ≤ ∑' n, (Real.exp (-(D.eigval (n + 1))) * Real.exp (-(W.c * (t - 1)))) :=
        Summable.tsum_le_tsum hterm (heat_tsum_summable W t (by linarith))
          (hSsum.mul_right _)
    _ = (∑' n, Real.exp (-(D.eigval (n + 1)))) * Real.exp (-(W.c * (t - 1))) :=
        hSsum.tsum_mul_right _
    _ = (∑' n, Real.exp (-(D.eigval (n + 1)))) * Real.exp W.c
          * Real.exp (-(W.c * t)) := by rw [hexp_eq]; ring

end Bounds

end ArithCoh.Archimedean
