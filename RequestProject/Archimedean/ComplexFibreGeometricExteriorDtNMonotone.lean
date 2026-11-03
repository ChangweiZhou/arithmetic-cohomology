module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRealOperator

set_option autoImplicit false

/-!
# Original geometric DtN Green quadratic form and monotonicity

The actual exterior DtN is now a real-linear PARTIAL operator with
dense domain on the true real-valued Haar circle Hilbert space.
This file retains the exact compact exterior Green energy on that
operator graph, including Wentworth's physical factor 2π and the
scalar Dolbeault factor 4.

Because the graph is a REAL submodule, the original Green positivity
also applies to differences of two genuine harmonic boundary/normal
pairs. This is the original operator's monotonicity in the actual
real Haar-L² metric. It does NOT, by itself, assert symmetry,
self-adjointness, or identification with |D|.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance originalDtNMonotoneTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- Every original geometric DtN operator graph pair has an ORIGINAL
smooth harmonic exterior representation whose actual compact-exterior
Dirichlet energy is exactly the radius-scaled Haar pairing with
factor 2π and scalar Wirtinger factor 4. -/
theorem complexFibreActualExteriorRealDtNRealOperator_green
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain) :
    ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
      (2 * Real.pi) *
        (inner ℂ ((v : realBoundarySubspace) : H)
          ((complexFibreActualExteriorRealDtNRealOperator
            C σ hSmooth P A j b hBj v :
              realBoundarySubspace) : H)).re =
        4 * (∫ p in
          ((complexFibreLineFrameChart C σ hSmooth O j).symm ''
            Metric.closedBall (0 : ℂ) (Real.exp b))ᶜ,
          (complexFibreScalarFormEnergyDensity C σ hSmooth A
            (complexFibreGlobalScalarDbar C σ hSmooth
              (complexFibreSmoothScalarRealPart C σ hSmooth F))).val p
          ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A).re := by
  have hpair := LinearPMap.mem_graph
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj) v
  rw [complexFibreActualExteriorRealDtNRealOperator_graph] at hpair
  have hRaw : (((v : realBoundarySubspace) : H),
      ((complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj v : realBoundarySubspace) : H)) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj := hpair
  exact complexFibreActualExteriorRealDtNRelation_green
    C σ hSmooth P A j b hBj _ hRaw

/-- MONOTONICITY of the genuine original geometric DtN:
the difference of any two values in its actual real domain has
nonnegative pairing with the difference of their actual scaled
geometric outward normals. This follows from REAL graph linearity
and original compact-exterior Green positivity, not a supplied
Fourier |D| or operator-monotonicity axiom. -/
theorem complexFibreActualExteriorRealDtNRealOperator_monotone
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v w : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain) :
    0 ≤ (inner ℂ
      (((v : realBoundarySubspace) : H) -
        ((w : realBoundarySubspace) : H))
      (((complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj v : realBoundarySubspace) : H) -
       ((complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj w : realBoundarySubspace) : H))).re := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  let S := complexFibreActualExteriorRealDtNRealGraph
    C σ hSmooth P A j b hBj
  have hv : ((v : realBoundarySubspace), T v) ∈ S := by
    have h := LinearPMap.mem_graph T v
    rw [complexFibreActualExteriorRealDtNRealOperator_graph] at h
    exact h
  have hw : ((w : realBoundarySubspace), T w) ∈ S := by
    have h := LinearPMap.mem_graph T w
    rw [complexFibreActualExteriorRealDtNRealOperator_graph] at h
    exact h
  have hsub := S.sub_mem hv hw
  have hRaw :
      ((((v : realBoundarySubspace) -
        (w : realBoundarySubspace)) : realBoundarySubspace) : H,
        (((T v - T w : realBoundarySubspace) : realBoundarySubspace) : H)) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj := by
    change ((v : realBoundarySubspace) -
      (w : realBoundarySubspace),
      T v - T w) ∈ S at hsub
    exact hsub
  have hpositive := complexFibreActualExteriorRealDtNRelation_nonneg
    C σ hSmooth P A j b hBj _ hRaw
  simpa only [Submodule.coe_sub] using hpositive

end ArithCoh.Archimedean
end
