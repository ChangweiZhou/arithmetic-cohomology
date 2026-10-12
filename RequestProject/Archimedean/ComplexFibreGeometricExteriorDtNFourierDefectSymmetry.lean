module

public import RequestProject.Archimedean.WentworthCircleAbsDSymmetric
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNFourierDefect
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNSymmetry

set_option autoImplicit false

/-!
# Symmetric REAL quadratic form of the ACTUAL geometric Fourier defect

The genuine original compact-exterior Dirichlet-to-Neumann operator
Λ_ext is a densely defined positive REAL symmetric operator on
the real-valued probability-Haar L² boundary subspace.

The genuine two-sided |D| Fourier multiplier is also Hermitian
symmetric on its MAXIMAL weighted Fourier domain. The separately
proved geometric Sobolev-core comparison places every actual original
harmonic exterior trace in that exact maximal domain.

We therefore derive symmetry of the LITERAL defect

               Q_geom v = Λ_ext v - |D| v

on the ORIGINAL geometric harmonic-exterior core, in the REAL
part of the genuine complex Haar pairing.

This is an UNCONDITIONAL form-level theorem about the constructed
operator, NOT a claim that Q_geom extends boundedly to real L²,
preserves the real-valued subspace, is compact/smoothing, or that
Λ_ext is self-adjoint. Those require further geometric estimates.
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

local instance genuineFourierDefectSymmetryTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The ACTUAL original geometric DtN-minus-two-sided-|D|
defect has a symmetric REAL quadratic-form pairing on every
pair of original globally smooth harmonic exterior traces.

This is not a conditional theorem about a chosen bounded Fourier
perturbation: both summands are the independently constructed
original geometric operator and maximal Haar Fourier multiplier. -/
theorem complexFibreActualExteriorDtNFourierDefect_real_symmetric
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v w : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain) :
    (inner ℂ (((v : E) : HC))
      (complexFibreActualExteriorDtNFourierDefect
        C σ hSmooth P A j b hBj w)).re =
    (inner ℂ (((w : E) : HC))
      (complexFibreActualExteriorDtNFourierDefect
        C σ hSmooth P A j b hBj v)).re := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  let Q := complexFibreActualExteriorDtNFourierDefect
    C σ hSmooth P A j b hBj
  let av := complexFibreActualExteriorRealDtNCoreToAbsD
    C σ hSmooth P A j b hBj v
  let aw := complexFibreActualExteriorRealDtNCoreToAbsD
    C σ hSmooth P A j b hBj w
  have hQv : Q v = (((T v : E) : HC)) - absD av := rfl
  have hQw : Q w = (((T w : E) : HC)) - absD aw := rfl
  have hT :
      (inner ℂ (((v : E) : HC)) (((T w : E) : HC))).re =
      (inner ℂ (((w : E) : HC)) (((T v : E) : HC))).re :=
    complexFibreActualExteriorRealDtNRealOperator_real_symmetric
      C σ hSmooth P A j b hBj v w
  have hAbs0 := absD_real_symmetric av aw
  have hAbs :
      (inner ℂ (((v : E) : HC)) (absD aw)).re =
      (inner ℂ (((w : E) : HC)) (absD av)).re := hAbs0
  change (inner ℂ (((v : E) : HC)) (Q w)).re =
    (inner ℂ (((w : E) : HC)) (Q v)).re
  rw [hQw, hQv, inner_sub_right, inner_sub_right,
    Complex.sub_re, Complex.sub_re]
  rw [hT, hAbs]

/-- In particular the off-diagonal real form is invariant under
interchanging the ACTUAL geometric harmonic exterior inputs;
this is the precise symmetry needed by a later real bounded
extension of Q_geom, if such an extension is constructed. -/
theorem complexFibreActualExteriorDtNFourierDefect_real_form_eq
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v w : (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).domain) :
    (inner ℂ (((v : E) : HC))
      (complexFibreActualExteriorDtNFourierDefect
        C σ hSmooth P A j b hBj w)).re -
    (inner ℂ (((w : E) : HC))
      (complexFibreActualExteriorDtNFourierDefect
        C σ hSmooth P A j b hBj v)).re = 0 := by
  rw [complexFibreActualExteriorDtNFourierDefect_real_symmetric
    C σ hSmooth P A j b hBj v w, sub_self]

end ArithCoh.Archimedean
end
