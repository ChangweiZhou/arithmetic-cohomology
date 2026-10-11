module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRelationSymmetry
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNRealOperator

set_option autoImplicit false

/-!
# Genuine symmetry of the densely defined ORIGINAL REAL exterior DtN

The true geometric real DtN relation is already single-valued and
gives a densely defined partial real-linear operator on the
closed REAL-valued Haar circle Hilbert subspace. The missing symmetry
now follows from the previously derived ORIGINAL two-field compact
Green localization and original bilinear disk Green identity.

Both operator inputs are actual geometric harmonic exterior traces.
We apply the original mixed relation reciprocity to their exactly
represented graph pairs. Neither positivity alone nor an abstract
selfadjoint DtN axiom is used.

The equality is stated in the existing complex-Haar boundary inner
product, which preserves the probability-Haar normalization. Since
both value and normal are REAL-valued L² classes, this is precisely
the required underlying real symmetric pairing as well.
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
local instance realGeometricDtNSymmetryTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- TRUE symmetry of the ACTUAL geometrically defined exterior
Dirichlet-to-Neumann partial operator on the REAL Haar-L²
boundary space: the off-diagonal mixed normal pairings coincide.

This is a mixed Green equality on original globally smooth
harmonic exterior representatives, not an abstract self-adjoint
extension or Fourier-model assumption. -/
theorem complexFibreActualExteriorRealDtNRealOperator_symmetric
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v w : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain) :
    inner ℂ
      (((v : realBoundarySubspace) : H))
      (((complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj w :
          realBoundarySubspace) : H)) =
    inner ℂ
      (((w : realBoundarySubspace) : H))
      (((complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj v :
          realBoundarySubspace) : H)) := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  have hv : (((v : realBoundarySubspace) : H),
      ((T v : realBoundarySubspace) : H)) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj := by
    have h := LinearPMap.mem_graph T v
    rw [complexFibreActualExteriorRealDtNRealOperator_graph] at h
    exact h
  have hw : (((w : realBoundarySubspace) : H),
      ((T w : realBoundarySubspace) : H)) ∈
      complexFibreActualExteriorRealDtNRelation
        C σ hSmooth P A j b hBj := by
    have h := LinearPMap.mem_graph T w
    rw [complexFibreActualExteriorRealDtNRealOperator_graph] at h
    exact h
  exact complexFibreActualExteriorRealDtNRelation_mixed_symm
    C σ hSmooth P A j b hBj _ _ hv hw

/-- The corresponding equality of REAL parts, explicitly suitable
for the underlying real Hilbert pairing. The exact complex-Haar
symmetry above is stronger for the genuine original real boundary
classes. -/
theorem complexFibreActualExteriorRealDtNRealOperator_real_symmetric
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v w : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain) :
    (inner ℂ
      (((v : realBoundarySubspace) : H))
      (((complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj w :
          realBoundarySubspace) : H))).re =
    (inner ℂ
      (((w : realBoundarySubspace) : H))
      (((complexFibreActualExteriorRealDtNRealOperator
        C σ hSmooth P A j b hBj v :
          realBoundarySubspace) : H))).re := by
  exact congrArg Complex.re
    (complexFibreActualExteriorRealDtNRealOperator_symmetric
      C σ hSmooth P A j b hBj v w)

end ArithCoh.Archimedean
end
