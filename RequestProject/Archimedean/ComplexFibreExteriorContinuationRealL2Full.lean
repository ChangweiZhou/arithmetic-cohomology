module

public import RequestProject.Archimedean.ComplexFibreExteriorContinuationClosure
public import RequestProject.Archimedean.ComplexFibreHarmonicExteriorRealTraceFullDensity
public import RequestProject.Archimedean.ComplexFibreSmoothCircleTraceCutoffIndependence
public import RequestProject.Archimedean.ComplexFibreHarmonicExteriorRealTraceApproximation

set_option autoImplicit false

/-!
# Identify the actual outer restriction's full REAL boundary-L² domain

The original exterior continuation was defined only on the closure of the
actual inner geometric trace range. Separately, actual harmonic exteriors
were shown to have real-Haar L²-dense traces. This source-only producer
connects the two ORIGINAL constructions, taking care that:

* an outer restriction for a ≤ b uses harmonic scalars on the exterior
  of the INNER circle a, not a new Dirichlet solution;
* the earlier density theorem at radius a uses witnesses harmonic past
  a smaller circle r < a;
* the chart-cutoff radius b is auxiliary, and equality of original
  traces with the cutoff at a needs the proved cutoff-independence law;
* the range closure is the actual real-valued Hilbert subspace E,
  NOT the whole complex L² space.

The resulting bounded map is the genuine inverse-direction outer
restriction E^{-1} on the full REAL circle L², with operator norm ≤ 1.

This does not claim that inward harmonic extension exists on all H¹,
nor that the geometric exterior DtN is maximal or self-adjoint.

Source-only candidate; Lean/lake compilation is expressly not run.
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

local instance fullRealContinuationTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Derive the smaller-radius chart inclusion required to compare
the true original inner circle cutoff with the larger outer one. -/
private theorem inner_closedDisk_in_chart
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
  (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hab)).trans hBj

/-- Original smooth harmonic exteriors with a smaller constrained disk
supply inner traces in the ORIGINAL continuation relation.

This is the key range inclusion; it uses monotonicity of genuine
harmonicity on the compact exterior, not a newly postulated trace map. -/
theorem complexFibreActualHarmonicTrace_subset_continuationInnerDomain
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreActualSmoothRealHarmonicExteriorTraceSet
      C σ hSmooth P A j a
        (inner_closedDisk_in_chart C σ hSmooth j a b hab hBj) ⊆
    (Submodule.map (LinearMap.fst ℝ HC HC)
      (complexFibreExteriorContinuationGraph
        C σ hSmooth P A j a b hBj) : Set HC) := by
  intro v hv
  obtain ⟨c, r, hcr, hra, F, hF, rfl⟩ := hv
  let fR := complexFibreSmoothScalarRealPart C σ hSmooth F
  have hR : fR ∈ complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j a :=
    complexFibreRealHarmonicExteriorSpace_mono
      C σ hSmooth P A j r a hra.le fR hF
  let f : complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j a := ⟨fR, hR⟩
  have hInner :=
    complexFibreExteriorContinuation_innerTrace_mem
      C σ hSmooth P A j a b hBj f
  have hCut :=
    complexFibreSmoothScalarRealCircleTraceAt_cutoff_eq
      C σ hSmooth F j a b hab
      (inner_closedDisk_in_chart C σ hSmooth j a b hab hBj) hBj
  rw [hCut]
  exact hInner

/-- Exact original REAL-L² domain identification:
the closure of the genuine *inner* trace domain of the geometric
outer restriction is ALL real-valued Haar L², not complex Haar L².

The reverse inclusion is from reality of the actual Cartesian scalar
trace, while forward inclusion uses the proved original harmonic
exterior trace-density theorem at the inner radius. -/
theorem complexFibreExteriorContinuation_innerDomain_closure_eq_realHaar
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (Submodule.map (LinearMap.fst ℝ HC HC)
      (complexFibreExteriorContinuationGraph
        C σ hSmooth P A j a b hBj)).topologicalClosure = E := by
  let D : Submodule ℝ HC :=
    Submodule.map (LinearMap.fst ℝ HC HC)
      (complexFibreExteriorContinuationGraph
        C σ hSmooth P A j a b hBj)
  have hDreal : (D : Set HC) ⊆ (E : Set HC) := by
    intro v hv
    obtain ⟨pair, hp, hvEq⟩ := hv
    obtain ⟨f, hf⟩ := hp
    have hReal := roundDiskTrace_mem_realBoundarySubspace
      (complexFibreScalarRealDiskField C σ hSmooth
        (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
        j b hBj)
      (complexFibreScalarRealDiskField_smooth C σ hSmooth
        (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
        j b hBj) a
    have hTrace : v = complexFibreScalarCircleTraceLinearMap
        C σ hSmooth j b hBj a
          (f : complexFibreSmoothScalarSubmodule C σ hSmooth) := by
      calc
        v = pair.1 := hvEq.symm
        _ = (complexFibreExteriorContinuationTracePair
          C σ hSmooth P A j a b hBj f).1 :=
          congrArg Prod.fst hf.symm
        _ = _ := rfl
    rw [hTrace]
    exact hReal
  have hRange :
      complexFibreActualSmoothRealHarmonicExteriorTraceSet
        C σ hSmooth P A j a
        (inner_closedDisk_in_chart C σ hSmooth j a b hab hBj) ⊆
      (D : Set HC) :=
    complexFibreActualHarmonicTrace_subset_continuationInnerDomain
      C σ hSmooth P A j a b hab hBj
  have hDense : (E : Set HC) ⊆ closure (D : Set HC) := by
    rw [← complexFibreActualSmoothHarmonicExteriorRealTrace_closure_eq
      C σ hSmooth P A j a
      (inner_closedDisk_in_chart C σ hSmooth j a b hab hBj)]
    exact closure_mono hRange
  have hEqSet : closure (D : Set HC) = (E : Set HC) :=
    Set.Subset.antisymm
      (closure_minimal hDreal realBoundarySubspace_isClosed) hDense
  have hEqCarrier : (D.topologicalClosure : Set HC) = (E : Set HC) := by
    simpa only [Submodule.topologicalClosure_coe] using hEqSet
  exact SetLike.ext' hEqCarrier

/-- The actual inverse-direction restriction from the inner to the
outer circle, extended to ALL REAL-valued Haar L² data. This is a
continuous operator constructed from the original geometric relation
and proved real trace density; no abstract continuation operator is
provided as a hypothesis. -/
noncomputable def complexFibreExteriorContinuationFullRealL2
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    E →L[ℝ] HC := by
  let D : Submodule ℝ HC :=
    Submodule.map (LinearMap.fst ℝ HC HC)
      (complexFibreExteriorContinuationGraph C σ hSmooth P A j a b hBj)
  have hEq : D.topologicalClosure = E :=
    complexFibreExteriorContinuation_innerDomain_closure_eq_realHaar
      C σ hSmooth P A j a b hab hBj
  have hSub : E ≤ D.topologicalClosure := by rw [hEq]
  let i : E →ₗ[ℝ] D.topologicalClosure := Submodule.inclusion hSub
  let iC : E →L[ℝ] D.topologicalClosure :=
    i.mkContinuous 1 (by
      intro x
      change ‖(x : HC)‖ ≤ 1 * ‖x‖
      simp)
  exact (complexFibreExteriorContinuationClosure
    C σ hSmooth P A j a b hBj hab).comp iC

/-- The full real-L² outer restriction remains contractive in
the *true* probability-Haar norm. No inward continuation bound. -/
theorem complexFibreExteriorContinuationFullRealL2_norm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (x : E) :
    ‖complexFibreExteriorContinuationFullRealL2
      C σ hSmooth P A j a b hab hBj x‖ ≤ ‖x‖ := by
  unfold complexFibreExteriorContinuationFullRealL2
  let D : Submodule ℝ HC :=
    Submodule.map (LinearMap.fst ℝ HC HC)
      (complexFibreExteriorContinuationGraph C σ hSmooth P A j a b hBj)
  let hEq : D.topologicalClosure = E :=
    complexFibreExteriorContinuation_innerDomain_closure_eq_realHaar
      C σ hSmooth P A j a b hab hBj
  let hSub : E ≤ D.topologicalClosure := by rw [hEq]
  let i : E →ₗ[ℝ] D.topologicalClosure := Submodule.inclusion hSub
  let iC : E →L[ℝ] D.topologicalClosure :=
    i.mkContinuous 1 (by
      intro z
      change ‖(z : HC)‖ ≤ 1 * ‖z‖
      simp)
  have hBound :=
    complexFibreExteriorContinuationClosure_apply_norm_le
      C σ hSmooth P A j a b hBj hab (iC x)
  change ‖(complexFibreExteriorContinuationClosure
    C σ hSmooth P A j a b hBj hab) (iC x)‖ ≤ ‖x‖
  have hNorm : ‖iC x‖ = ‖x‖ := rfl
  simpa only [hNorm] using hBound

end ArithCoh.Archimedean
end
