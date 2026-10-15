module

public import RequestProject.Archimedean.MellinZeta_Bounds
public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.Complex.Basic

/-!
# Mellin/zeta — continuity of the heat trace (PROVED)

The heat trace `θ(t) = h + ∑' e^{-tλ_n}` is continuous on `(0,∞)`:
on each compact `Icc a b` (`0 < a`) the series converges uniformly
by the Weierstrass M-test, and a uniform limit of continuous functions
is continuous. Hence `thetaSubH` is continuous on `Ioi 0`, giving the
local integrability needed for Mathlib's Mellin machinery.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped RealInnerProductSpace

namespace ArithCoh.Archimedean

section Continuity

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}
  {D : VariationalEigenData emb B} {H : HeatTraceData D}

/-- The exponential series is continuous on each `Icc a b` (`0 < a`),
by uniform convergence (Weierstrass M-test). -/
theorem tsum_exp_continuousOn_Icc (W : WeylLowerBound D) {a b : ℝ} (ha : 0 < a) :
    ContinuousOn (fun t : ℝ => ∑' n, Real.exp (-(t * D.eigval (n + 1))))
      (Set.Icc a b) := by
  have hunif : TendstoUniformlyOn
      (fun s' : Finset ℕ => fun t : ℝ => ∑ n ∈ s', Real.exp (-(t * D.eigval (n + 1))))
      (fun t : ℝ => ∑' n, Real.exp (-(t * D.eigval (n + 1))))
      atTop (Set.Icc a b) :=
    tendstoUniformlyOn_tsum (heat_tsum_summable W a ha) (fun n t ht => by
      have e1 : ‖Real.exp (-(t * D.eigval (n + 1)))‖
          = Real.exp (-(t * D.eigval (n + 1))) :=
        Real.norm_of_nonneg (Real.exp_pos _).le
      rw [e1]
      apply Real.exp_le_exp.mpr
      have hlam : 0 < D.eigval (n + 1) := eigval_pos_of_weyl W n
      nlinarith [ht.1, hlam])
  apply hunif.continuousOn
  rw [Filter.frequently_atTop]
  intro a
  refine ⟨a, le_rfl, ?_⟩
  apply continuousOn_finset_sum
  intro n _
  have hce : Continuous (fun t : ℝ => Real.exp (-(t * D.eigval (n + 1)))) := by
    fun_prop
  exact hce.continuousOn

/-- The heat trace is continuous on `(0,∞)`. -/
theorem theta_continuousOn (W : WeylLowerBound D) :
    ContinuousOn (fun t : ℝ => H.theta t) (Set.Ioi 0) := by
  intro x hx
  have hxpos : (0:ℝ) < x := hx
  have hnhd : Set.Icc (x / 2) (x + 1) ∈ 𝓝 x :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hcont : ContinuousOn (fun t : ℝ => H.theta t) (Set.Icc (x / 2) (x + 1)) := by
    have htsum := tsum_exp_continuousOn_Icc (D := D) W (b := x + 1)
      (show (0:ℝ) < x / 2 by linarith)
    have heq : Set.EqOn (fun t : ℝ => H.theta t)
        (fun t : ℝ => (H.kerDim : ℝ) + ∑' n, Real.exp (-(t * D.eigval (n + 1))))
        (Set.Icc (x / 2) (x + 1)) := by
      intro t ht
      have htpos : (0:ℝ) < t := lt_of_lt_of_le (by linarith : (0:ℝ) < x / 2) ht.1
      simpa using H.theta_eq_tsum t htpos
    have h2 : ContinuousOn
        (fun t : ℝ => (H.kerDim : ℝ) + ∑' n, Real.exp (-(t * D.eigval (n + 1))))
        (Set.Icc (x / 2) (x + 1)) :=
      continuousOn_const.add htsum
    exact h2.congr heq
  exact (hcont.continuousAt hnhd).continuousWithinAt

/-- `thetaSubH` is continuous on `(0,∞)`. -/
theorem thetaSubH_continuousOn (W : WeylLowerBound D) :
    ContinuousOn (thetaSubH H) (Set.Ioi 0) := by
  have hθ := theta_continuousOn (D := D) (H := H) W
  have heq : Set.EqOn (thetaSubH H)
      (fun t : ℝ => ((H.theta t - (H.kerDim : ℝ) : ℝ):ℂ)) (Set.Ioi 0) := fun _ _ => rfl
  have h2 : ContinuousOn (fun t : ℝ => ((H.theta t - (H.kerDim : ℝ) : ℝ):ℂ))
      (Set.Ioi 0) := by
    have hsub := hθ.sub (continuousOn_const (c := (H.kerDim : ℝ)))
    have hcomp := (Complex.continuous_ofReal.continuousOn (s := Set.univ)).comp hsub
      (fun _ _ => Set.mem_univ _)
    exact hcomp.congr (fun t _ => rfl)
  exact h2.congr heq

/-- Local integrability for the Mellin black box. -/
theorem thetaSubH_locallyIntegrableOn (W : WeylLowerBound D) :
    LocallyIntegrableOn (thetaSubH H) (Set.Ioi 0) volume :=
  (thetaSubH_continuousOn W).locallyIntegrableOn measurableSet_Ioi

end Continuity

end ArithCoh.Archimedean
