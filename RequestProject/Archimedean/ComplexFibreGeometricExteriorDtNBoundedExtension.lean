module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNBoundedRemainder
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNFourierDefectSymmetry
public import Mathlib.Analysis.Normed.Operator.Extend

set_option autoImplicit false

/-!
# BOUNDED extension of the ACTUAL geometric exterior DtN Fourier defect

The original geometrically defined, real-linear Fourier correction
Q_geom = Λ_ext - |D| on globally smooth real harmonic exterior
boundary traces satisfies the freshly derived original two-circle
bound:

    ‖Q_geom(v)‖_H ≤ (2/(b-a))‖v‖_H.

For any fixed inner/outer circles a<b whose closed coordinate disks
lie in the original chart, this produces a genuine bounded
real-linear map from the FULL REAL-valued probability-Haar circle L²
space to the original complex Haar L² (viewed over ℝ), by the
existing dense geometric harmonic exterior boundary domain.

This is not a conditional bounded Q interface. The bound and the
density are independently proved upstream on the ACTUAL geometry.
Neither real-valuedness of the OUTPUT, geometric domain equality
with the maximal |D| domain, nor essential self-adjointness
of the geometric DtN is inferred here. Those are separate gates.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "E" => realBoundarySubspace
local notation "HC" => WentworthCircle.H

local instance actualBoundedFourierDefectTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The dense ACTUAL domain inclusion used by the extension.
It is the original geometric smooth harmonic-exterior DtN domain,
not a new test function subspace. -/
theorem complexFibreActualExteriorRealDtNCore_denseInRealHaar
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a : ℝ)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    DenseRange
      ((complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j a hAj).domain.subtype :
          (complexFibreActualExteriorRealDtNRealOperator
            C σ hSmooth P A j a hAj).domain →ₗ[ℝ] E) := by
  change DenseRange (Subtype.val :
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).domain → E)
  exact (denseRange_subtype_val).mpr
    (complexFibreActualExteriorRealDtNRealOperator_denseDomain
      C σ hSmooth P A j a hAj)

/-- The ACTUAL geometric DtN minus the TRUE two-sided Fourier |D|
has a canonical bounded real-linear extension to the ENTIRE real
probability-Haar L² boundary space, with values in the existing
complex Haar L² regarded as a real Hilbert space.

This is constructed by norm extension from the TRUE ORIGINAL
dense smooth harmonic exterior core and its TWO-CIRCLE geometric
Wronskian/Parseval estimate. No arbitrary Q is supplied. -/
noncomputable def complexFibreActualExteriorBoundedFourierDefect
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    E →L[ℝ] HC :=
  (complexFibreActualExteriorDtNFourierDefect
    C σ hSmooth P A j a hAj).extendOfNorm
      (complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j a hAj).domain.subtype

/-- Agreement of the BOUNDED GEOMETRIC extension with
Λ_ext - |D| on EVERY original globally smooth real harmonic
exterior graph element. Thus the new operator has the actual
geometric normal, not a model Fourier correction, on its core. -/
theorem complexFibreActualExteriorBoundedFourierDefect_ofCore
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j a hAj).domain) :
    complexFibreActualExteriorBoundedFourierDefect
       C σ hSmooth P A j a b hab hAj hBj (v : E) =
    complexFibreActualExteriorDtNFourierDefect
      C σ hSmooth P A j a hAj v := by
  exact LinearMap.extendOfNorm_eq
    (complexFibreActualExteriorRealDtNCore_denseInRealHaar
      C σ hSmooth P A j a hAj)
    ⟨2 / (b - a), by
      intro w
      simpa only [Submodule.subtype_apply, Submodule.coe_norm] using
        complexFibreActualExteriorDtNFourierDefect_norm_le_twoCircle
          C σ hSmooth P A j a b hab hAj hBj w⟩ v

/-- Uniform ACTUAL two-circle operator norm estimate on ALL real
Haar L² data, not just the original smooth harmonic core.
The only constant is the explicit 2/(b-a) from the proven
physical collar Wronskian and Parseval argument. -/
theorem complexFibreActualExteriorBoundedFourierDefect_norm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : E) :
    ‖complexFibreActualExteriorBoundedFourierDefect
       C σ hSmooth P A j a b hab hAj hBj v‖ ≤
      (2 / (b - a)) * ‖v‖ := by
  exact LinearMap.norm_extendOfNorm_apply_le
    (complexFibreActualExteriorRealDtNCore_denseInRealHaar
      C σ hSmooth P A j a hAj)
    (2 / (b - a))
    (by
      intro w
      simpa only [Submodule.subtype_apply, Submodule.coe_norm] using
        complexFibreActualExteriorDtNFourierDefect_norm_le_twoCircle
          C σ hSmooth P A j a b hab hAj hBj w) v

/-- Operator norm bound on the ACTUAL extended geometric Fourier
correction, independent of the choice of original harmonic
representative and of the data v. -/
theorem complexFibreActualExteriorBoundedFourierDefect_opNorm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ‖complexFibreActualExteriorBoundedFourierDefect
      C σ hSmooth P A j a b hab hAj hBj‖ ≤ 2 / (b - a) := by
  have hpos : 0 ≤ 2 / (b - a) := by positivity
  exact (complexFibreActualExteriorBoundedFourierDefect
    C σ hSmooth P A j a b hab hAj hBj).opNorm_le_bound
      hpos (complexFibreActualExteriorBoundedFourierDefect_norm_le
        C σ hSmooth P A j a b hab hAj hBj)

end ArithCoh.Archimedean
end
