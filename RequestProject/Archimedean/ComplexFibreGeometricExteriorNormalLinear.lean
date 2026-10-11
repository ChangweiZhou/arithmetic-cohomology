module

public import RequestProject.Archimedean.WentworthGeometricNormalLongitudinal
public import RequestProject.Archimedean.ComplexFibreScalarCircleTraceLinear

set_option autoImplicit false

/-!
# REAL linearity of the genuine geometric exterior scaled-normal trace

The actual scaled exterior normal is the negative of the longitudinal
Cartesian derivative at the original geometric circle. Additivity and
real scalar linearity now follow from the REAL Fréchet differential
and the original probability-Haar trace linearity.

No abstract DtN boundary symbol, extraneous metric correction,
or exterior boundary-value existence assumption is introduced.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

open WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance geometricNormalLinearTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The actual original scaled exterior normal is additive in globally
smooth scalar input, proved through the original smooth disk field,
its REAL Cartesian derivative, and genuine Haar circle descent. -/
theorem complexFibreSmoothExteriorScaledNormalAt_add
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f g : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothExteriorScaledNormalAt
      C σ hSmooth j b hBj (f + g) =
    complexFibreSmoothExteriorScaledNormalAt
      C σ hSmooth j b hBj f +
    complexFibreSmoothExteriorScaledNormalAt
      C σ hSmooth j b hBj g := by
  let uf := complexFibreScalarRealDiskField C σ hSmooth f j b hBj
  let ug := complexFibreScalarRealDiskField C σ hSmooth g j b hBj
  have huf : ContDiff ℝ 2 uf :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj
  have hug : ContDiff ℝ 2 ug :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth g j b hBj
  have hfield :
      complexFibreScalarRealDiskField C σ hSmooth (f + g) j b hBj =
        uf + ug :=
    complexFibreScalarRealDiskField_add C σ hSmooth f g j b hBj
  have hpull : logPullback (uf + ug) =
      logPullback uf + logPullback ug := rfl
  have htrace :=
    longitudinalTrace_add_smooth
      (logPullback uf) (logPullback ug)
      (contDiff_logPullback huf)
      (contDiff_logPullback hug)
      (logPullback_periodic uf) (logPullback_periodic ug) b
  calc
    complexFibreSmoothExteriorScaledNormalAt
        C σ hSmooth j b hBj (f + g) =
      -(longitudinalTrace (logPullback (uf + ug))
        (contDiff_logPullback (huf.add hug))
        (logPullback_periodic (uf + ug)) b) := by
      rw [complexFibreSmoothExteriorScaledNormalAt_eq_neg_longitudinal,
        hfield]
    _ = -(longitudinalTrace (logPullback uf)
          (contDiff_logPullback huf) (logPullback_periodic uf) b +
        longitudinalTrace (logPullback ug)
          (contDiff_logPullback hug) (logPullback_periodic ug) b) := by
      rw [hpull]
      exact congrArg Neg.neg htrace
    _ = _ := by
      rw [neg_add]
      rw [complexFibreSmoothExteriorScaledNormalAt_eq_neg_longitudinal,
        complexFibreSmoothExteriorScaledNormalAt_eq_neg_longitudinal]

/-- The ORIGINAL exterior normal is real-linear, not falsely complex-linear
on the original real harmonic boundary-value problem. -/
theorem complexFibreSmoothExteriorScaledNormalAt_real_smul
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (r : ℝ) (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreSmoothExteriorScaledNormalAt
      C σ hSmooth j b hBj (r • f) =
      r • complexFibreSmoothExteriorScaledNormalAt
        C σ hSmooth j b hBj f := by
  let u := complexFibreScalarRealDiskField C σ hSmooth f j b hBj
  have hu : ContDiff ℝ 2 u :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj
  have hfield :
      complexFibreScalarRealDiskField C σ hSmooth (r • f) j b hBj =
        r • u :=
    complexFibreScalarRealDiskField_real_smul
      C σ hSmooth r f j b hBj
  have hpull : logPullback (r • u) = r • logPullback u := rfl
  have htrace := longitudinalTrace_real_smul_smooth r
    (logPullback u) (contDiff_logPullback hu)
    (logPullback_periodic u) b
  calc
    complexFibreSmoothExteriorScaledNormalAt
        C σ hSmooth j b hBj (r • f) =
      -(longitudinalTrace (logPullback (r • u))
        (contDiff_logPullback (hu.const_smul r))
        (logPullback_periodic (r • u)) b) := by
      rw [complexFibreSmoothExteriorScaledNormalAt_eq_neg_longitudinal,
        hfield]
    _ = -(r • longitudinalTrace (logPullback u)
          (contDiff_logPullback hu) (logPullback_periodic u) b) := by
      rw [hpull]
      exact congrArg Neg.neg htrace
    _ = _ := by
      rw [smul_neg]
      rw [complexFibreSmoothExteriorScaledNormalAt_eq_neg_longitudinal]

/-- Real-linear map of the original globally smooth scalar into the
original geometric radius-scaled exterior Haar normal, built from its
proved additivity and scalar compatibility. -/
def complexFibreSmoothExteriorScaledNormalLinearMap
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreSmoothScalarSubmodule C σ hSmooth →ₗ[ℝ]
      WentworthCircle.H where
  toFun := complexFibreSmoothExteriorScaledNormalAt
    C σ hSmooth j b hBj
  map_add' := complexFibreSmoothExteriorScaledNormalAt_add
    C σ hSmooth j b hBj
  map_smul' := complexFibreSmoothExteriorScaledNormalAt_real_smul
    C σ hSmooth j b hBj

end ArithCoh.Archimedean
end
