module

public import RequestProject.Archimedean.WentworthLongitudinalTraceLinear
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRealPair
public import RequestProject.Archimedean.ComplexFibreSmoothCircleTraceCutoffIndependence

set_option autoImplicit false

/-!
# The geometric scaled exterior normal is MINUS the actual longitudinal trace

We derive the original geometric exterior sign and exact physical radius
cancellation from the already constructed innerNormal_eq derivative formula.
At ε=exp(b), the original innerNormal is -ε⁻¹ ∂ₜ; the scaled exterior
normal is ε times this, hence precisely -∂ₜ. This is an equality IN THE
ORIGINAL probability-Haar circle L² Hilbert space, not a Fourier symbol.

The result eliminates the radius and orientation ambiguity in subsequent
real-linearity and geometric DtN uniqueness proofs.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open WentworthCircle

/-- The original exterior-oriented derivative is the negative
logarithmic derivative divided by the physical radius, in the
actual complex Haar-L² circle space regarded over ℝ. -/
theorem innerNormalTrace_eq_neg_inv_longitudinalTrace
    (v : Plane → ℝ) (hv : ContDiff ℝ 2 v)
    (hper : ∀ t, Function.Periodic (fun θ => v (t, θ)) (2 * Real.pi))
    (b : ℝ) :
    innerNormalTrace v hv hper (Real.exp b) (Real.exp_ne_zero b) =
      (-(Real.exp b)⁻¹) • longitudinalTrace v hv hper b := by
  have hcont : Continuous (fun θ : ℝ => dx v (b, θ)) :=
    (contDiff_dx hv).continuous.comp (continuous_const.prodMk continuous_id)
  have hperiod : Function.Periodic (fun θ : ℝ => dx v (b, θ))
      (2 * Real.pi) :=
    dx_periodic (hv.differentiable (by norm_num)) (2 * Real.pi) hper b
  have hf :
      innerNormalTrace v hv hper (Real.exp b) (Real.exp_ne_zero b) =
        periodicTrace
          ((-(Real.exp b)⁻¹) • (fun θ : ℝ => dx v (b, θ)))
          (hcont.const_smul (-(Real.exp b)⁻¹))
          (fun θ => by
            simp only [Pi.smul_apply]
            rw [hperiod θ]) := by
    unfold innerNormalTrace
    apply periodicTrace_congr_values
    intro θ
    rw [innerNormal_eq (hv.differentiable (by norm_num))
      (Real.exp b) (Real.exp_ne_zero b) θ, Real.log_exp]
    simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf]
  exact periodicTrace_real_smul (-(Real.exp b)⁻¹)
    (fun θ : ℝ => dx v (b, θ)) hcont hperiod

/-- For every actual smooth real Cartesian field, its original
radius-scaled exterior (outward) normal is exactly MINUS the
longitudinal logarithmic derivative trace, with no residual
exp(b) or 2π factor. -/
theorem exteriorScaledNormal_eq_neg_longitudinalTrace
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u) (b : ℝ) :
    (Real.exp b : ℂ) • (-roundDiskNormalTrace u hu b) =
      -(longitudinalTrace (logPullback u)
        (contDiff_logPullback hu) (logPullback_periodic u) b) := by
  let v := logPullback u
  let hv : ContDiff ℝ 2 v := contDiff_logPullback hu
  let hper := logPullback_periodic u
  have hinner := innerNormalTrace_eq_neg_inv_longitudinalTrace
    v hv hper b
  change (Real.exp b : ℂ) • (-(-innerNormalTrace v hv hper
      (Real.exp b) (Real.exp_ne_zero b))) =
    -longitudinalTrace v hv hper b
  simp only [neg_neg, Complex.real_smul]
  rw [hinner, smul_smul]
  have hs : Real.exp b * (-(Real.exp b)⁻¹) = -1 := by
    field_simp [Real.exp_ne_zero b]
    ring
  rw [hs, neg_one_smul]

end ArithCoh.Archimedean.WentworthCollar

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

open WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance realDtNLongitudinalTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The genuine scaled exterior normal of an ORIGINAL globally smooth
scalar is the negative of the logarithmic longitudinal trace of its
constructed original real coordinate disk field. -/
theorem complexFibreSmoothExteriorScaledNormalAt_eq_neg_longitudinal
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothExteriorScaledNormalAt C σ hSmooth j b hBj f =
    -(longitudinalTrace
      (logPullback (complexFibreScalarRealDiskField
        C σ hSmooth f j b hBj))
      (contDiff_logPullback
        (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj))
      (logPullback_periodic
        (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)) b) :=
  exteriorScaledNormal_eq_neg_longitudinalTrace _
    (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj) b

end ArithCoh.Archimedean
end
