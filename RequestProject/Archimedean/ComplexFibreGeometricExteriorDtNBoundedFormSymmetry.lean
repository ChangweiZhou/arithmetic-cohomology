module

public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNBoundedExtension
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNFourierDefectSymmetry

set_option autoImplicit false

/-!
# REAL Hilbert form symmetry of the ACTUAL bounded geometric DtN Fourier defect

The previous module constructed a BOUNDED real-linear map
  Q_bounded : H_real ->L[ℝ] H_complex
from the real original smooth harmonic exterior DtN remainder
  Q_geom = Λ_ext - |D|
using the ACTUAL two-circle Wronskian and Parseval estimate.

The earlier original-geometry mixed Green theorem and the genuine
maximal two-sided Fourier |D| Hermitian symmetry independently
established symmetry of Re inner(v,Q_geom w) on that dense core.

Here we extend the true two-variable identity in BOTH arguments by
real-Haar dense-core closure and bounded-map continuity. This is a
nonconditional global quadratic form statement about the already
constructed bounded GEOMETRIC remainder, not about an arbitrary
assumed bounded perturbation.

Preservation of the real-valued codomain and the full unbounded
geometric graph-domain comparison remain separate; in particular
the proof does NOT claim the geometric DtN is self-adjoint.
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

local instance boundedGeometricDefectFormTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- The ACTUAL norm-extended compact-surface geometric Fourier
remainder is symmetric with respect to the ORIGINAL real part
of the complex probability-Haar boundary inner product, for
ALL real-valued Haar-L² boundary data (not merely smooth tests).

The proof extends the mixed Green/|D| core symmetry by density
in each variable and continuity of the proven bounded map. -/
theorem complexFibreActualExteriorBoundedFourierDefect_real_symmetric
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v w : E) :
    (inner ℂ ((v : E) : HC)
      (complexFibreActualExteriorBoundedFourierDefect
        C σ hSmooth P A j a b hab hAj hBj w)).re =
    (inner ℂ ((w : E) : HC)
      (complexFibreActualExteriorBoundedFourierDefect
        C σ hSmooth P A j a b hab hAj hBj v)).re := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j a hAj
  let Q := complexFibreActualExteriorBoundedFourierDefect
    C σ hSmooth P A j a b hab hAj hBj
  have hdense : DenseRange (T.domain.subtype : T.domain →ₗ[ℝ] E) :=
    complexFibreActualExteriorRealDtNCore_denseInRealHaar
      C σ hSmooth P A j a hAj
  have hcore (x y : T.domain) :
      (inner ℂ (((x : E) : HC)) (Q (y : E))).re =
        (inner ℂ (((y : E) : HC)) (Q (x : E))).re := by
    change (inner ℂ (((x : E) : HC))
      (complexFibreActualExteriorBoundedFourierDefect
        C σ hSmooth P A j a b hab hAj hBj (y : E))).re =
      (inner ℂ (((y : E) : HC))
        (complexFibreActualExteriorBoundedFourierDefect
          C σ hSmooth P A j a b hab hAj hBj (x : E))).re
    rw [complexFibreActualExteriorBoundedFourierDefect_ofCore
       C σ hSmooth P A j a b hab hAj hBj x,
      complexFibreActualExteriorBoundedFourierDefect_ofCore
       C σ hSmooth P A j a b hab hAj hBj y]
    exact complexFibreActualExteriorDtNFourierDefect_real_symmetric
      C σ hSmooth P A j a hAj x y
  have hcore_left (x : T.domain) (z : E) :
      (inner ℂ (((x : E) : HC)) (Q z)).re =
        (inner ℂ ((z : E) : HC) (Q (x : E))).re := by
    apply DenseRange.induction_on hdense z
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · intro y
      exact hcore x y
  change (inner ℂ ((v : E) : HC) (Q w)).re =
    (inner ℂ ((w : E) : HC) (Q v)).re
  apply DenseRange.induction_on hdense v
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intro x
    exact hcore_left x w

/-- The antisymmetric part of the true geometric bounded
DtN-minus-|D| quadratic-form pairing vanishes identically
on the entire original real Haar boundary space. -/
theorem complexFibreActualExteriorBoundedFourierDefect_skewForm_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (v w : E) :
    (inner ℂ ((v : E) : HC)
      (complexFibreActualExteriorBoundedFourierDefect
        C σ hSmooth P A j a b hab hAj hBj w)).re -
    (inner ℂ ((w : E) : HC)
      (complexFibreActualExteriorBoundedFourierDefect
        C σ hSmooth P A j a b hab hAj hBj v)).re = 0 := by
  rw [complexFibreActualExteriorBoundedFourierDefect_real_symmetric
    C σ hSmooth P A j a b hab hAj hBj v w, sub_self]

end ArithCoh.Archimedean
end
