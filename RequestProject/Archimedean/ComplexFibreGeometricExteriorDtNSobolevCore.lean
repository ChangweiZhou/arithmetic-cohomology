module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRealOperator
public import RequestProject.Archimedean.WentworthRoundDiskSobolevTrace

set_option autoImplicit false

/-!
# The ORIGINAL geometric DtN graph sits in the true two-sided H¹ × H¹

For every real smooth harmonic exterior of the actual compact complex
fibre, both original circle value and radius-scaled outward normal
have weighted ℓ² Fourier coefficients. This proves Sobolev regularity
on the domain of the ORIGINAL geometrically defined partial operator,
not on its L² graph closure. In particular it is not a claim that
the geometric DtN equals the universal Fourier |D|.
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
local notation "E" => realBoundarySubspace
local notation "HC" => WentworthCircle.H

local instance geometricDtNSobolevTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Every ORIGINAL geometric harmonic exterior boundary/normal pair
has both components in the true maximal two-sided |D| domain.
No Sobolev regularity hypothesis is supplied to the theorem. -/
theorem complexFibreActualExteriorRealDtNRelation_sobolev_pair
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (p : HC × HC)
    (hp : p ∈ complexFibreActualExteriorRealDtNRelation
      C σ hSmooth P A j b hBj) :
    p.1 ∈ absDDomain ∧ p.2 ∈ absDDomain := by
  obtain ⟨a, r, har, hrb, F, hF, htrace, hnormal⟩ := hp
  let f := complexFibreSmoothScalarRealPart C σ hSmooth F
  let u := complexFibreScalarRealDiskField C σ hSmooth f j b hBj
  have hu : ContDiff ℝ 2 u :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj
  constructor
  · rw [htrace]
    change roundDiskTrace u hu b ∈ absDDomain
    exact roundDiskTrace_mem_absDDomain u hu b
  · rw [hnormal]
    change (Real.exp b : ℂ) • (-roundDiskNormalTrace u hu b) ∈ absDDomain
    exact absDDomain.smul_mem (Real.exp b : ℂ)
      (absDDomain.neg_mem (roundDiskNormalTrace_mem_absDDomain u hu b))

/-- Both components of every ORIGINAL geometric real DtN operator
graph point lie in H¹ of the actual circle, before graph closure. -/
theorem complexFibreActualExteriorRealDtNRealOperator_sobolev_pair
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain) :
    (((v : E) : HC) ∈ absDDomain) ∧
      ((((complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj) v : E) : HC) ∈ absDDomain) := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  have hp : (((v : E) : HC), ((T v : E) : HC)) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj := by
    have h := LinearPMap.mem_graph T v
    rw [complexFibreActualExteriorRealDtNRealOperator_graph] at h
    exact h
  exact complexFibreActualExteriorRealDtNRelation_sobolev_pair
    C σ hSmooth P A j b hBj _ hp

/-- The genuine original geometric DtN boundary domain maps
linearly into the two-sided Fourier H¹ domain (as a REAL space). -/
def complexFibreActualExteriorRealDtNCoreToAbsD
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain →ₗ[ℝ] absDDomain where
  toFun v :=
    ⟨(((v : E) : HC)),
      (complexFibreActualExteriorRealDtNRealOperator_sobolev_pair
        C σ hSmooth P A j b hBj v).1⟩
  map_add' v w := by
    apply Subtype.ext
    rfl
  map_smul' r v := by
    apply Subtype.ext
    rfl

end ArithCoh.Archimedean

end
