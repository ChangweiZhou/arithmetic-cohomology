module

public import RequestProject.Archimedean.ComplexFibreScalarCircleTraceLinearCore
public import RequestProject.Archimedean.ComplexFibreSmoothScalarRealPointwise

/-! Exact original smooth real Haar trace and pointwise cutoff-congruence interface. -/
set_option autoImplicit false

@[expose] public noncomputable section
open scoped ContDiff Topology

namespace ArithCoh.Archimedean.WentworthCircle

/-- Equality of actual underlying periodic real values gives equality
of the corresponding genuine Haar-L² circle traces, regardless of
proof witnesses for regularity and periodicity. -/
theorem periodicTrace_congr_values
    (f g : ℝ → ℝ) (hf : Continuous f) (hg : Continuous g)
    (hp : Function.Periodic f (2 * Real.pi))
    (hq : Function.Periodic g (2 * Real.pi))
    (hfg : ∀ θ, f θ = g θ) :
    periodicTrace f hf hp = periodicTrace g hg hq := by
  have he : f = g := funext hfg
  subst g
  rfl

end ArithCoh.Archimedean.WentworthCircle

namespace ArithCoh.Archimedean.WentworthCollar

open WentworthCircle

/-- Literal equality of the original smooth Cartesian fields at one
physical circle implies equality of their actual Haar-L² circle traces. -/
theorem roundDiskTrace_congr_circle_values
    (u v : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hv : ContDiff ℝ 2 v) (t : ℝ)
    (h : ∀ θ, logPullback u (t, θ) = logPullback v (t, θ)) :
    roundDiskTrace u hu t = roundDiskTrace v hv t := by
  change periodicTrace (fun θ => logPullback u (t, θ))
      ((contDiff_logPullback hu).continuous.comp
        (continuous_const.prodMk continuous_id))
      (logPullback_periodic u t) =
    periodicTrace (fun θ => logPullback v (t, θ))
      ((contDiff_logPullback hv).continuous.comp
        (continuous_const.prodMk continuous_id))
      (logPullback_periodic v t)
  exact periodicTrace_congr_values _ _ _ _ _ _ h

end ArithCoh.Archimedean.WentworthCollar

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology Distributions
namespace ArithCoh.Archimedean
open WentworthCollar WentworthCircle
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance smoothRealCircleTraceCoreTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- An original smooth real circle trace, not a trace difference.
The real-projection map is only REAL-linear as required. -/
def complexFibreSmoothScalarRealCircleTraceAt
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreSmoothScalarSubmodule C σ hSmooth →ₗ[ℝ]
      WentworthCircle.H :=
  (complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj b).comp
    (complexFibreSmoothScalarRealProjectionLinear C σ hSmooth)

end ArithCoh.Archimedean
end
