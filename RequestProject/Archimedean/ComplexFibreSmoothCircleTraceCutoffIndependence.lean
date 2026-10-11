module

public import RequestProject.Archimedean.ComplexFibreIntegratedRealSingleTrace
public import RequestProject.Archimedean.ComplexFibreScalarCircleMass

set_option autoImplicit false

/-!
# Original geometric circle trace is independent of the compact chart cutoff

The Cartesian real disk field is constructed with a cutoff whose outer
radius is only an auxiliary device for making a global smooth plane
extension. Its literal values on ANY smaller circle are the original
smooth scalar values. Hence the genuine probability-Haar boundary trace
does not depend on which enclosing disk cutoff was selected.

This consistency is needed to identify the now-constructed completed
individual traces T_a,T_b with the completed difference D_{a,b}.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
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

namespace ArithCoh.Archimedean

open WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance smoothCircleCutoffIndepTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- An actual smooth scalar evaluated at the inner geometric circle
is independent of whether its Cartesian extension was built with the
inner closed disk or any larger closed disk. The result is an equality
IN THE GENUINE CIRCLE L² SPACE, not just equality of symbolic traces. -/
theorem complexFibreSmoothScalarRealCircleTraceAt_cutoff_eq
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j a hAj f =
      complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj a
        (complexFibreSmoothScalarRealPart C σ hSmooth f) := by
  let r := complexFibreSmoothScalarRealPart C σ hSmooth f
  have hr : ∀ p, (r.val p).im = 0 :=
    complexFibreSmoothScalarRealPart_im C σ hSmooth f
  change roundDiskTrace
      (complexFibreScalarRealDiskField C σ hSmooth r j a hAj)
      (complexFibreScalarRealDiskField_smooth C σ hSmooth r j a hAj) a =
    roundDiskTrace
      (complexFibreScalarRealDiskField C σ hSmooth r j b hBj)
      (complexFibreScalarRealDiskField_smooth C σ hSmooth r j b hBj) a
  apply roundDiskTrace_congr_circle_values
  intro θ
  have h₁ := complexFibreScalarRealDiskField_circle_value
    C σ hSmooth r hr j a a le_rfl hAj θ
  have h₂ := complexFibreScalarRealDiskField_circle_value
    C σ hSmooth r hr j b a hab hBj θ
  exact h₁.trans h₂.symm

end ArithCoh.Archimedean
end
