module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorNormalLinear
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRelation

set_option autoImplicit false

/-!
# The ORIGINAL exterior geometric real DtN relation is a REAL submodule

Two original globally smooth real harmonic exterior representatives may
be harmonic outside different coordinate disks. Their sum is harmonic
outside the larger disk. This is a literal original-geometry fact,
derived below from the open disk inclusions and the existing real
harmonic-exterior submodule.

The boundary value and physical scaled exterior normal are proved
real-linear in the ORIGINAL globally smooth scalar. Consequently the
entire genuine geometric relation is a real submodule of H×H.

No normal uniqueness or Fourier DtN model is assumed. This real
submodule property is precisely the missing hypothesis that lets
positivity and the previously established DENSE real domain imply
single-valuedness.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance geometricRealRelationSubmoduleTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- A real harmonic field outside an original smaller coordinate disk
is also harmonic outside any larger one. No harmonicity assumption on
a new domain is given by the caller; it is transported via the exact
inclusion of the ORIGINAL physical chart disks. -/
theorem complexFibreRealHarmonicExteriorSpace_mono
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (r s : ℝ) (hrs : r ≤ s)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : f ∈ complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j r) :
    f ∈ complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j s := by
  obtain ⟨hreal, hharm⟩ :=
    (mem_complexFibreRealHarmonicExteriorSpace
      C σ hSmooth P A j r f).mp hf
  apply (mem_complexFibreRealHarmonicExteriorSpace
    C σ hSmooth P A j s f).mpr
  refine ⟨hreal, ?_⟩
  intro p hp
  apply hharm p
  intro hsmall
  apply hp
  exact Set.image_mono
    (Metric.ball_subset_ball (Real.exp_le_exp.mpr hrs)) hsmall

/-- Every ACTUAL exterior geometric DtN relation pair has a real
scalar multiple in the same relation. Harmonicity, boundary values
and scaled normals all come from the original smooth field. -/
theorem complexFibreActualExteriorRealDtNRelation_smul_mem
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (c : ℝ) (v : H × H)
    (hv : v ∈ complexFibreActualExteriorRealDtNRelation
      C σ hSmooth P A j b hBj) :
    c • v ∈ complexFibreActualExteriorRealDtNRelation
      C σ hSmooth P A j b hBj := by
  obtain ⟨a, r, har, hrb, F, hF, hval, hnormal⟩ := hv
  refine ⟨a, r, har, hrb, c • F, ?_, ?_, ?_⟩
  · have hr :=
      (complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r).smul_mem
        c hF
    change complexFibreSmoothScalarRealPart C σ hSmooth (c • F) ∈ _
    rw [show complexFibreSmoothScalarRealPart C σ hSmooth (c • F) =
      c • complexFibreSmoothScalarRealPart C σ hSmooth F from
      (complexFibreSmoothScalarRealProjectionLinear C σ hSmooth).map_smul c F]
    exact hr
  · change c • v.1 =
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj (c • F)
    rw [hval]
    exact ((complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj).map_smul c F).symm
  · change c • v.2 =
      complexFibreSmoothExteriorScaledNormalAt
        C σ hSmooth j b hBj
          (complexFibreSmoothScalarRealPart C σ hSmooth (c • F))
    rw [show complexFibreSmoothScalarRealPart C σ hSmooth (c • F) =
      c • complexFibreSmoothScalarRealPart C σ hSmooth F from
      (complexFibreSmoothScalarRealProjectionLinear C σ hSmooth).map_smul c F]
    rw [← hnormal]
    exact (complexFibreSmoothExteriorScaledNormalLinearMap
      C σ hSmooth j b hBj).map_smul c _ |>.symm

/-- The original genuine exterior DtN relation is ADDITIVELY CLOSED
despite representatives being harmonic outside distinct inner radii:
both become harmonic outside r=max(r₁,r₂)<b. -/
theorem complexFibreActualExteriorRealDtNRelation_add_mem
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v w : H × H)
    (hv : v ∈ complexFibreActualExteriorRealDtNRelation
      C σ hSmooth P A j b hBj)
    (hw : w ∈ complexFibreActualExteriorRealDtNRelation
      C σ hSmooth P A j b hBj) :
    v + w ∈ complexFibreActualExteriorRealDtNRelation
      C σ hSmooth P A j b hBj := by
  obtain ⟨a₁, r₁, ha₁, hr₁, F₁, hF₁, hv₁, hv₂⟩ := hv
  obtain ⟨a₂, r₂, ha₂, hr₂, F₂, hF₂, hw₁, hw₂⟩ := hw
  let r := max r₁ r₂
  have hrb : r < b := max_lt hr₁ hr₂
  have hFr₁ : complexFibreSmoothScalarRealPart C σ hSmooth F₁ ∈
      complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r :=
    complexFibreRealHarmonicExteriorSpace_mono
      C σ hSmooth P A j r₁ r (le_max_left _ _) _ hF₁
  have hFr₂ : complexFibreSmoothScalarRealPart C σ hSmooth F₂ ∈
      complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r :=
    complexFibreRealHarmonicExteriorSpace_mono
      C σ hSmooth P A j r₂ r (le_max_right _ _) _ hF₂
  refine ⟨r - 1, r, by linarith, hrb, F₁ + F₂, ?_, ?_, ?_⟩
  · have hh :=
      (complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r).add_mem
        hFr₁ hFr₂
    change complexFibreSmoothScalarRealPart C σ hSmooth (F₁ + F₂) ∈ _
    rw [show complexFibreSmoothScalarRealPart C σ hSmooth (F₁ + F₂) =
      complexFibreSmoothScalarRealPart C σ hSmooth F₁ +
        complexFibreSmoothScalarRealPart C σ hSmooth F₂ from
      (complexFibreSmoothScalarRealProjectionLinear C σ hSmooth).map_add F₁ F₂]
    exact hh
  · change v.1 + w.1 =
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj (F₁ + F₂)
    rw [hv₁, hw₁]
    exact ((complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj).map_add F₁ F₂).symm
  · change v.2 + w.2 =
      complexFibreSmoothExteriorScaledNormalAt C σ hSmooth j b hBj
        (complexFibreSmoothScalarRealPart C σ hSmooth (F₁ + F₂))
    rw [show complexFibreSmoothScalarRealPart C σ hSmooth (F₁ + F₂) =
      complexFibreSmoothScalarRealPart C σ hSmooth F₁ +
        complexFibreSmoothScalarRealPart C σ hSmooth F₂ from
      (complexFibreSmoothScalarRealProjectionLinear C σ hSmooth).map_add F₁ F₂]
    rw [hv₂, hw₂]
    exact ((complexFibreSmoothExteriorScaledNormalLinearMap
      C σ hSmooth j b hBj).map_add _ _).symm

/-- The zero boundary pair is represented by the original globally
smooth ZERO harmonic scalar, outside any sufficiently small disk. -/
theorem complexFibreActualExteriorRealDtNRelation_zero_mem
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (0 : H × H) ∈ complexFibreActualExteriorRealDtNRelation
      C σ hSmooth P A j b hBj := by
  let F : complexFibreSmoothScalarSubmodule C σ hSmooth := 0
  refine ⟨b - 2, b - 1, by linarith, by linarith, F, ?_, ?_, ?_⟩
  · have hreal : complexFibreSmoothScalarRealPart C σ hSmooth F = 0 :=
      (complexFibreSmoothScalarRealProjectionLinear C σ hSmooth).map_zero
    rw [hreal]
    exact (complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j
      (b - 1)).zero_mem
  · change (0 : H) = complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj F
    exact ((complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj).map_zero).symm
  · change (0 : H) =
      complexFibreSmoothExteriorScaledNormalAt C σ hSmooth j b hBj
        (complexFibreSmoothScalarRealPart C σ hSmooth F)
    rw [(complexFibreSmoothScalarRealProjectionLinear C σ hSmooth).map_zero]
    exact ((complexFibreSmoothExteriorScaledNormalLinearMap
      C σ hSmooth j b hBj).map_zero).symm

/-- The genuine original geometric exterior REAL DtN relation is a
real-linear submodule of H × H; linearity is proved for its ORIGINAL
harmonic smooth representatives with varying inner radii. -/
def complexFibreActualExteriorRealDtNSubmodule
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    Submodule ℝ (H × H) where
  carrier := complexFibreActualExteriorRealDtNRelation
    C σ hSmooth P A j b hBj
  zero_mem' :=
    complexFibreActualExteriorRealDtNRelation_zero_mem
      C σ hSmooth P A j b hBj
  add_mem' :=
    complexFibreActualExteriorRealDtNRelation_add_mem
      C σ hSmooth P A j b hBj
  smul_mem' :=
    complexFibreActualExteriorRealDtNRelation_smul_mem
      C σ hSmooth P A j b hBj

end ArithCoh.Archimedean
end
