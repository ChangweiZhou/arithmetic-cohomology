module

public import RequestProject.Archimedean.MellinZeta_BigO
public import RequestProject.Archimedean.MellinZeta_PerMode

/-!
# Mellin/zeta — interchange setup (PROVED)

Mellin convergence of `θ − h` for `Re s > 1` from Mathlib's
`mellinConvergent_of_isBigO_rpow_exp` (the black box), the real
dominating integrability, and finiteness of the dominating `lintegral`.
These justify the sum/integral interchange in the zeta–Mellin identity.
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology Asymptotics
open scoped RealInnerProductSpace ENNReal

namespace ArithCoh.Archimedean

section InterchangeSetup

variable {V L : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup L] [InnerProductSpace ℝ L] [CompleteSpace L]
  {emb : V →L[ℝ] L} {B : V →L[ℝ] V →L[ℝ] ℝ}
  {D : VariationalEigenData emb B} {H : HeatTraceData D}

/-- Mellin convergence of `θ − h` for `Re s > 1` (black box). -/
theorem mellinConvergent_thetaSubH (W : WeylLowerBound D) {s : ℂ} (hs : 1 < s.re) :
    MellinConvergent (thetaSubH H) s := by
  have htop : (thetaSubH H) =O[atTop] (fun t : ℝ => Real.exp (-W.c * t)) := by
    simpa [neg_mul] using thetaSubH_isBigO_atTop W
  exact mellinConvergent_of_isBigO_rpow_exp W.c_pos
    (thetaSubH_locallyIntegrableOn W) htop thetaSubH_isBigO_nhdsZero hs

/-- Real dominating integrability: `t^{σ-1}(θ(t) − h)` on `(0,∞)`. -/
theorem integrableOn_thetaSubH_rpow (W : WeylLowerBound D) {s : ℂ} (hs : 1 < s.re) :
    IntegrableOn (fun t : ℝ => t ^ (s.re - 1) * (H.theta t - H.kerDim))
      (Set.Ioi 0) := by
  have hmc := mellinConvergent_thetaSubH (H := H) W hs
  have haesm : AEStronglyMeasurable (thetaSubH H) (volume.restrict (Set.Ioi 0)) :=
    (thetaSubH_continuousOn W).aestronglyMeasurable measurableSet_Ioi
  have h1 := (mellin_convergent_iff_norm (f := thetaSubH H) (T := Set.Ioi 0) (s := s)
    Set.Subset.rfl measurableSet_Ioi haesm).mp hmc
  have heq : ∀ t ∈ Set.Ioi 0,
      t ^ (s.re - 1) * ‖thetaSubH H t‖ = t ^ (s.re - 1) * (H.theta t - H.kerDim) := by
    intro t ht
    have hnn : 0 ≤ H.theta t - H.kerDim := thetaSubH_nonneg ht
    have e1 : ‖thetaSubH H t‖ = H.theta t - H.kerDim := by
      simp only [thetaSubH]
      norm_cast
      exact abs_of_nonneg hnn
    rw [e1]
  exact (integrableOn_congr_fun heq measurableSet_Ioi).mp h1

/-- The dominating `lintegral` is finite. -/
theorem lintegral_dominating_ne_top (W : WeylLowerBound D) {s : ℂ} (hs : 1 < s.re) :
    ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (t ^ (s.re - 1) * (H.theta t - H.kerDim))
      ≠ ∞ := by
  have hint := integrableOn_thetaSubH_rpow (H := H) W hs
  have hnn : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)),
      0 ≤ t ^ (s.re - 1) * (H.theta t - H.kerDim) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (Real.rpow_nonneg ht.le _) (thetaSubH_nonneg ht)
  have heq := ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [← heq]
  exact ENNReal.ofReal_ne_top

end InterchangeSetup

end ArithCoh.Archimedean
