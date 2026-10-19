import RequestProject.Archimedean.ThetaFamily.AbelMovingPointLogTransition
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Differentiation of the actual separated logarithmic integral. Compact
support and the fixed annulus provide the uniform integrable derivative bound. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Set Metric MeasureTheory
open ArithCoh.Curves
open scoped Topology
namespace ArithCoh.Archimedean.ThetaFamily
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

/-- The parameter derivative is justified under the integral on the literal
compact annular support; no differentiation-under-integral premise is used. -/
theorem AbelChartDisk.movingPointLogIntegral_hasDerivAt
    (D : AbelChartDisk C σ hSmooth) {S : Set ℂ} (hS : IsCompact S)
    (hSD : S ⊆ D.movingPointAnnulus C σ hSmooth)
    {B : ℂ → ℂ} (hB : ContinuousOn B S) {q : ℂ}
    (hq : q ∈ ball D.center (D.radius / 4)) :
    HasDerivAt
      (fun w => ∫ z in S, B z * D.movingPointLogTransition C σ hSmooth w z)
      (∫ z in S, B z * (-(z - q)⁻¹)) q := by
  let U := ball D.center (D.radius / 4)
  have hsep {w z : ℂ} (hw : w ∈ U) (hz : z ∈ S) :
      D.radius / 4 < ‖z - w‖ := by
    have hw' : ‖w - D.center‖ < D.radius / 4 := by
      simpa only [U, mem_ball, dist_eq_norm] using hw
    have hz' : D.radius / 2 < ‖z - D.center‖ := (hSD hz).1
    have ht : ‖z - D.center‖ ≤ ‖z - w‖ + ‖w - D.center‖ := by
      simpa only [dist_eq_norm] using dist_triangle z w D.center
    linarith
  have hne {w z : ℂ} (hw : w ∈ U) (hz : z ∈ S) : z - w ≠ 0 :=
    norm_pos_iff.mp ((by linarith [D.positive] : 0 < D.radius / 4).trans (hsep hw hz))
  have hF (w : ℂ) (hw : w ∈ U) :
      IntegrableOn (fun z => B z * D.movingPointLogTransition C σ hSmooth w z) S :=
    (hB.mul ((D.movingPointLogTransition_analyticOnNhd C σ hSmooth hw).continuousOn.mono hSD)).integrableOn_compact hS
  have hF' (w : ℂ) (hw : w ∈ U) :
      IntegrableOn (fun z => B z * (-(z - w)⁻¹)) S :=
    (hB.mul (((continuousOn_id.sub continuousOn_const).inv₀ (fun z hz => hne hw hz)).neg)).integrableOn_compact hS
  have hbound : IntegrableOn (fun z => ‖B z‖ * (D.radius / 4)⁻¹) S :=
    (hB.norm.mul continuousOn_const).integrableOn_compact hS
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun w z => B z * D.movingPointLogTransition C σ hSmooth w z)
    (F' := fun w z => B z * (-(z - w)⁻¹))
    (μ := volume.restrict S) (s := U)
    (bound := fun z => ‖B z‖ * (D.radius / 4)⁻¹)
    (isOpen_ball.mem_nhds hq) ?_ (hF q hq) (hF' q hq).aestronglyMeasurable
    ?_ hbound ?_).2
  · filter_upwards [isOpen_ball.mem_nhds hq] with w hw
    exact (hF w hw).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    intro w hw
    rw [norm_mul, norm_neg, norm_inv]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact inv_anti₀ (by linarith [D.positive]) (hsep hw hz).le
  · filter_upwards [ae_restrict_mem hS.measurableSet] with z hz
    intro w hw
    exact (D.movingPointLogTransition_hasDerivAt_parameter C σ hSmooth hw
      (hSD hz).1.le).const_mul (B z)

end ArithCoh.Archimedean.ThetaFamily
