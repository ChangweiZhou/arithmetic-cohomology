module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNOperator
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRealPair

set_option autoImplicit false

/-!
# The genuine exterior DtN operator on the REAL Haar circle Hilbert subspace

The original geometric operator was constructed on the ambient complex
Haar-L² space regarded over ℝ, with domain dense only in the CLOSED real
boundary subspace. This file performs the necessary true scalar and
codomain RESTRICTION before spectral or adjoint reasoning.

Both coordinates of EVERY original geometric relation pair were
separately proved to be real-valued. We take the comap of its ORIGINAL
real-linear graph along the genuine pair of real-boundary inclusions.
The zero-vertical theorem survives this restriction; Mathlib's actual
Submodule.toLinearPMap produces a densely defined real-linear partial
operator on the real Haar-L² boundary Hilbert space itself.

There is no assumption of complex-linearity, boundedness, selfadjointness,
or identification with the Fourier |n| multiplier.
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
local instance realDtNRestrictedTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "E" => realBoundarySubspace

/-- The ORIGINAL geometric DtN relation restricted to the true REAL
Haar-L² boundary Hilbert space in BOTH coordinates. This is the
literal comap of the proved genuine geometric relation, not an
independently declared operator graph. -/
def complexFibreActualExteriorRealDtNRealGraph
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    Submodule ℝ (E × E) :=
  (complexFibreActualExteriorRealDtNSubmodule
    C σ hSmooth P A j b hBj).comap
      ((E.subtype).prodMap E.subtype)

/-- The true densely-defined original REAL exterior DtN operator.
Its graph is the original genuine geometric boundary/normal relation,
restricted to original REAL Haar-L² on both sides. -/
def complexFibreActualExteriorRealDtNRealOperator
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    E →ₗ.[ℝ] E :=
  (complexFibreActualExteriorRealDtNRealGraph
    C σ hSmooth P A j b hBj).toLinearPMap

/-- The restricted real DtN graph is EXACTLY the original
geometric relation restricted along both real Haar inclusions.
No additional solutions or normals enter the graph. -/
theorem complexFibreActualExteriorRealDtNRealOperator_graph
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).graph =
    complexFibreActualExteriorRealDtNRealGraph
      C σ hSmooth P A j b hBj := by
  apply Submodule.toLinearPMap_graph_eq
  rintro ⟨v, n⟩ hn hzero
  change v = 0 at hzero
  subst v
  apply Subtype.ext
  have hActual : ((0 : H), (n : H)) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj := hn
  exact complexFibreActualExteriorRealDtNRelation_vertical_zero
    C σ hSmooth P A j b hBj (n : H) hActual

/-- The exact domain is the set of original smooth real harmonic
exterior traces, now regarded as elements of the REAL boundary type. -/
theorem complexFibreActualExteriorRealDtNRealOperator_domain_eq
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ((complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain : Set E) =
      {v : E | ∃ n : E,
        ((v : H), (n : H)) ∈
          complexFibreActualExteriorRealDtNRelation
            C σ hSmooth P A j b hBj} := by
  rw [complexFibreActualExteriorRealDtNRealOperator,
    Submodule.toLinearPMap_domain]
  ext v
  constructor
  · rintro ⟨⟨v₀, n⟩, hp, hv⟩
    change v₀ = v at hv
    exact ⟨n, hv ▸ hp⟩
  · rintro ⟨n, hn⟩
    exact ⟨(v, n), hn, rfl⟩

/-- The genuine real exterior operator is DENSELY DEFINED on its
correct, true real Haar-L² Hilbert space. The existing full real
harmonic exterior density theorem gives the closure exactly, while
the independently established reality of normals supplies the
necessary lift into the real codomain. -/
theorem complexFibreActualExteriorRealDtNRealOperator_denseDomain
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    Dense ((complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain : Set E) := by
  have hImage :
      (Subtype.val : E → H) '' ((complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj).domain : Set E) =
      {v : H | ∃ n : H,
        (v, n) ∈ complexFibreActualExteriorRealDtNRelation
          C σ hSmooth P A j b hBj} := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [complexFibreActualExteriorRealDtNRealOperator_domain_eq] at hw
      obtain ⟨n, hn⟩ := hw
      exact ⟨(n : H), hn⟩
    · rintro ⟨n, hn⟩
      obtain ⟨hv, hnReal⟩ :=
        complexFibreActualExteriorRealDtNRelation_components_real
          C σ hSmooth P A j b hBj (v, n) hn
      let w : E := ⟨v, hv⟩
      let normal : E := ⟨n, hnReal⟩
      refine ⟨w, ?_, rfl⟩
      rw [complexFibreActualExteriorRealDtNRealOperator_domain_eq]
      exact ⟨normal, hn⟩
  apply Subtype.dense_iff.mpr
  rw [hImage, complexFibreActualExteriorRealDtNRelation_domain_dense
    C σ hSmooth P A j b hBj]
  exact subset_rfl

/-- Every original real geometric exterior operator output satisfies
the genuine original zero-mean flux conservation identity. -/
theorem complexFibreActualExteriorRealDtNRealOperator_normal_mean_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain) :
    coeff ((complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj v : E) : H) 0 = 0 := by
  have hpair := LinearPMap.mem_graph
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj) v
  rw [complexFibreActualExteriorRealDtNRealOperator_graph] at hpair
  have hActual : (((v : E) : H),
      ((complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj v : E) : H)) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj := hpair
  exact complexFibreActualExteriorRealDtNRelation_normal_mean_zero
    C σ hSmooth P A j b hBj _ hActual

/-- The ORIGINAL compact-exterior Green energy remains nonnegative
for the actual DtN operator on the real-valued Hilbert boundary space. -/
theorem complexFibreActualExteriorRealDtNRealOperator_nonneg
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain) :
    0 ≤ (inner ℂ ((v : E) : H)
      ((complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj v : E) : H)).re := by
  have hpair := LinearPMap.mem_graph
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj) v
  rw [complexFibreActualExteriorRealDtNRealOperator_graph] at hpair
  have hActual : (((v : E) : H),
      ((complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj v : E) : H)) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj := hpair
  exact complexFibreActualExteriorRealDtNRelation_nonneg
    C σ hSmooth P A j b hBj _ hActual

end ArithCoh.Archimedean
end
