module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNCore
public import RequestProject.Archimedean.ComplexFibreHarmonicExteriorRealTraceFullDensity

set_option autoImplicit false

/-!
# The ORIGINAL dense geometric exterior Dirichlet-to-Neumann RELATION

The real harmonic exterior trace density theorem is already available
in the original compact complex fibre. The next Wentworth frontier
is the geometric exterior normal, not the abstract Fourier |V| symbol.

A relation (rather than a prematurely declared operator) is the
mathematically correct object before normal-trace uniqueness is proved:
its elements are PAIRS (original real Haar boundary value,
original radius-scaled exterior normal) arising from the SAME
original globally smooth harmonic exterior representative.

The FIRST projection of this relation is dense in the genuine closed
real-valued Haar-L² subspace, as a theorem built from the completed
minimizer construction and Fourier boundary tests.

Its SECOND coordinate obeys actual zero-mean conservation, while
the joint pairing is nonnegative and obeys the exact original
exterior Green identity. These are proved geometrically, with no
operator-domain or DtN single-valuedness assumption.

This file deliberately does not assert that two different harmonic
exterior representatives with the same trace have equal normal traces:
that is the NEXT explicit DtN graph obstruction.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCollar WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance exteriorDtNRelationTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Genuine original geometric exterior DtN relation in the
EXISTING complex Haar H × H (the inputs and normals are real).
No abstract Fourier operator or uniqueness datum is inserted.

The intermediate radius r is strictly smaller than the fixed outer
trace circle b, and the original global smooth scalar F has real
projection harmonic on the literal compact exterior. -/
def complexFibreActualExteriorRealDtNRelation
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    Set (H × H) :=
  {v | ∃ (a r : ℝ), a < r ∧ r < b ∧
    ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
      complexFibreSmoothScalarRealPart C σ hSmooth F ∈
        complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r ∧
      v.1 = complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj F ∧
      v.2 = complexFibreSmoothExteriorScaledNormalAt
        C σ hSmooth j b hBj
          (complexFibreSmoothScalarRealPart C σ hSmooth F)}

/-- The first projection of the ACTUAL geometric exterior relation
is EXACTLY the already constructed original smooth real harmonic
exterior trace set. This equality retains all original witnesses:
intermediate radius and a SINGLE geometric smooth representative. -/
theorem complexFibreActualExteriorRealDtNRelation_domain_eq
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    {v : H | ∃ n : H,
      (v, n) ∈ complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj} =
    complexFibreActualSmoothRealHarmonicExteriorTraceSet
      C σ hSmooth P A j b hBj := by
  ext v
  constructor
  · rintro ⟨n, a, r, har, hrb, F, hF, hv, hn⟩
    exact ⟨a, r, har, hrb, F, hF, hv⟩
  · rintro ⟨a, r, har, hrb, F, hF, hv⟩
    refine ⟨complexFibreSmoothExteriorScaledNormalAt
      C σ hSmooth j b hBj
        (complexFibreSmoothScalarRealPart C σ hSmooth F),
      a, r, har, hrb, F, hF, hv, rfl⟩

/-- The first projection of the ORIGINAL geometric exterior DtN
relation has closure EXACTLY the real-valued Haar-L² subspace
of the true complex H, not the complexification of the domain.

This is a consequence of the proved original minimizer / cutoff
locality / Fourier real-density mechanism and the relation's
explicit geometric definition. -/
theorem complexFibreActualExteriorRealDtNRelation_domain_dense
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    closure {v : H | ∃ n : H,
      (v, n) ∈ complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj} =
      (realBoundarySubspace : Set H) := by
  rw [complexFibreActualExteriorRealDtNRelation_domain_eq]
  exact complexFibreActualSmoothHarmonicExteriorRealTrace_closure_eq
    C σ hSmooth P A j b hBj

/-- The geometric exterior normal of EVERY original smooth
harmonic exterior has vanishing constant Fourier coefficient.
This is the ACTUAL global harmonic conservation law, not a
mean-zero condition imposed on the boundary value. -/
theorem complexFibreActualExteriorRealDtNRelation_normal_mean_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : H × H)
    (hv : v ∈ complexFibreActualExteriorRealDtNRelation
      C σ hSmooth P A j b hBj) :
    coeff v.2 0 = 0 := by
  obtain ⟨a, r, har, hrb, F, hF, hv₁, hv₂⟩ := hv
  rw [hv₂]
  exact complexFibreSmoothExteriorScaledNormal_mean_zero
    C σ hSmooth P A j r b hrb hBj
      (complexFibreSmoothScalarRealPart C σ hSmooth F) hF

/-- Positive semidefiniteness of the TRUE ORIGINAL geometric exterior
DtN relation, obtained from the compact-exterior Green energy of
the represented ORIGINAL smooth harmonic scalar. There is no
abstract positive extension hypothesis. -/
theorem complexFibreActualExteriorRealDtNRelation_nonneg
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : H × H)
    (hv : v ∈ complexFibreActualExteriorRealDtNRelation
      C σ hSmooth P A j b hBj) :
    0 ≤ (inner ℂ v.1 v.2).re := by
  obtain ⟨a, r, har, hrb, F, hF, hv₁, hv₂⟩ := hv
  rw [hv₁, hv₂]
  let f := complexFibreSmoothScalarRealPart C σ hSmooth F
  have hreal : ∀ p, (f.val p).im = 0 :=
    complexFibreSmoothScalarRealPart_im C σ hSmooth F
  have hTr :
      complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj F =
      complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj f := by
    change roundDiskTrace
      (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
      (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj) b =
      roundDiskTrace
        (complexFibreScalarRealDiskField C σ hSmooth
          (complexFibreSmoothScalarRealPart C σ hSmooth f) j b hBj)
        (complexFibreScalarRealDiskField_smooth C σ hSmooth
          (complexFibreSmoothScalarRealPart C σ hSmooth f) j b hBj) b
    rw [complexFibreSmoothScalarRealPart_eq_self
      C σ hSmooth f hreal]
  rw [hTr]
  exact complexFibreSmoothExteriorScaledNormal_nonneg
    C σ hSmooth P A j r b hrb hBj f hF

/-- Exact compact exterior energy represented by an ORIGINAL
geometric DtN relation pair. This proves the correct factor 4
from scalar Wirtinger normalization and factor 2π from probability
Haar versus arclength, before defining any DtN operator on a
function domain. -/
theorem complexFibreActualExteriorRealDtNRelation_green
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : H × H)
    (hv : v ∈ complexFibreActualExteriorRealDtNRelation
      C σ hSmooth P A j b hBj) :
    ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
      (2 * Real.pi) * (inner ℂ v.1 v.2).re =
        4 * (∫ p in
          ((complexFibreLineFrameChart C σ hSmooth O j).symm ''
            Metric.closedBall (0 : ℂ) (Real.exp b))ᶜ,
          (complexFibreScalarFormEnergyDensity C σ hSmooth A
            (complexFibreGlobalScalarDbar C σ hSmooth
              (complexFibreSmoothScalarRealPart C σ hSmooth F))).val p
          ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A).re := by
  obtain ⟨a, r, har, hrb, F, hF, hv₁, hv₂⟩ := hv
  refine ⟨F, ?_⟩
  rw [hv₁, hv₂]
  let f := complexFibreSmoothScalarRealPart C σ hSmooth F
  have hreal : ∀ p, (f.val p).im = 0 :=
    complexFibreSmoothScalarRealPart_im C σ hSmooth F
  have hTr :
      complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj F =
      complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj f := by
    change roundDiskTrace
      (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
      (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj) b =
      roundDiskTrace
        (complexFibreScalarRealDiskField C σ hSmooth
          (complexFibreSmoothScalarRealPart C σ hSmooth f) j b hBj)
        (complexFibreScalarRealDiskField_smooth C σ hSmooth
          (complexFibreSmoothScalarRealPart C σ hSmooth f) j b hBj) b
    rw [complexFibreSmoothScalarRealPart_eq_self
      C σ hSmooth f hreal]
  rw [hTr]
  exact complexFibreSmoothExteriorScaledNormal_green
    C σ hSmooth P A j r b hrb hBj f hF

end ArithCoh.Archimedean
end
