module

public import RequestProject.Archimedean.ComplexFibreExteriorContinuationRealRange
public import RequestProject.Archimedean.ComplexFibreExteriorContinuationGeometry
public import RequestProject.Archimedean.ComplexFibreSmoothCircleTraceCutoffIndependence

set_option autoImplicit false

/-!
# The completed original exterior continuation acts by original outer trace

The full real Haar bounded operator E_R^{-1} was built from the
closure of the true compact-surface harmonic inner-to-outer trace
graph. The exact action on the original smooth core needs to be
transported through BOTH inclusions (original inner trace range ->
its closure -> full real-valued Haar L²).

This source proves the pointwise comparison, retaining the SAME
original globally smooth harmonic scalar at both physical radii.
It is required before the two-circle geometric normal identity
can legitimately use the geometrically constructed bounded
continuation operator in Wentworth Proposition 3.5.

No assumed complex harmonic inverse, no arbitrary L² extension.
Source-only; no Lean/lake compilation, CI or axiom audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "HC" => WentworthCircle.H
local notation "E" => realBoundarySubspace

local instance actualSmoothContinuationTopology :
  TopologicalSpace (ComplexRationalPoint C σ) :=
    complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The genuine FULL real Haar outer-restriction map agrees with the
OUTER BOUNDARY VALUE of the SAME original smooth compact-exterior
harmonic scalar that provided its inner trace.

Importantly no inward harmonic extension on all L² is assumed:
this is the completed, bounded INNER-TO-OUTER direction only. -/
theorem complexFibreExteriorContinuationFullRealEndomorphism_of_originalSmooth
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreRealHarmonicExteriorSpace
       C σ hSmooth P A j a)
    (v : E)
    (hv : (v : HC) =
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j a hAj
        (f : complexFibreSmoothScalarSubmodule C σ hSmooth)) :
    ((complexFibreExteriorContinuationFullRealEndomorphism
      C σ hSmooth P A j a b hab hBj v : E) : HC) =
    complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj
      (f : complexFibreSmoothScalarSubmodule C σ hSmooth) := by
  let f₀ : complexFibreSmoothScalarSubmodule C σ hSmooth := f
  let D : Submodule ℝ HC :=
    Submodule.map (LinearMap.fst ℝ HC HC)
      (complexFibreExteriorContinuationGraph
        C σ hSmooth P A j a b hBj)
  have hCut :=
    complexFibreSmoothScalarRealCircleTraceAt_cutoff_eq
      C σ hSmooth f₀ j a b hab hAj hBj
  have hReal : ∀ p, (f₀.val p).im = 0 :=
    (mem_complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j a f₀).mp f.property |>.1
  rw [complexFibreSmoothScalarRealPart_eq_self
      C σ hSmooth f₀ hReal] at hCut
  have hvInner :
      (v : HC) =
      complexFibreScalarCircleTraceLinearMap
        C σ hSmooth j b hBj a f₀ :=
    hv.trans hCut
  have hSource :=
    complexFibreExteriorContinuation_innerTrace_mem
      C σ hSmooth P A j a b hBj f
  let x : D := ⟨(v : HC), by
    rw [hvInner]
    exact hSource⟩
  have hx :
      x = ⟨complexFibreScalarCircleTraceLinearMap
              C σ hSmooth j b hBj a f₀, hSource⟩ := by
    apply Subtype.ext
    exact hvInner
  have hEq : D.topologicalClosure = E :=
    complexFibreExteriorContinuation_innerDomain_closure_eq_realHaar
      C σ hSmooth P A j a b hab hBj
  have hSub : E ≤ D.topologicalClosure := by rw [hEq]
  let i : E →ₗ[ℝ] D.topologicalClosure := Submodule.inclusion hSub
  let iC : E →L[ℝ] D.topologicalClosure :=
    i.mkContinuous 1 (by
      intro z
      change ‖(z : HC)‖ ≤ 1 * ‖z‖
      simp)
  have hInclusion :
      iC v = Submodule.inclusion D.le_topologicalClosure x := by
    apply Subtype.ext
    rfl
  change
    complexFibreExteriorContinuationClosure
      C σ hSmooth P A j a b hBj hab (iC v) =
    complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj f₀
  rw [hInclusion,
      complexFibreExteriorContinuationClosure_eq
        C σ hSmooth P A j a b hBj hab x, hx,
      complexFibreExteriorContinuationRestriction_actual_trace
        C σ hSmooth P A j a b hBj hab f]
  have hB : ∀ p, (f₀.val p).im = 0 := hReal
  exact (complexFibreRealSmoothTrace_eq_roundDisk
    C σ hSmooth f₀ hB j b hBj).symm

end ArithCoh.Archimedean
end
