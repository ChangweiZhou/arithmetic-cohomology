import RequestProject.Archimedean.ComplexFibreOriginalDoublePointPushforwardSheaf
import RequestProject.Archimedean.ComplexFibreOriginalDoublePointCurveImmersion
import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Original-curve sheaf pushforward of the ACTUAL doubled-point quotient

The existing affine construction identifies
  (i_aff)_* O_{D(z,w)} ≅ tilde_S(S/I(z,w))
on Spec S, with S=Γ(W,O_{X_ℂ}) the ACTUAL original affine
complex-curve section ring. Independently, the original affine
open W has an actual IsAffineOpen.fromSpec open immersion
  j_W : Spec S → X_ℂ.

The actual local doubled-point immersion into the ORIGINAL
complex curve is i_curve = i_aff ≫ j_W. Reusing Mathlib's
Scheme.Modules.pushforwardComp, this module proves

  (i_curve)_* O_D
      ≅ (j_W)_* tilde_S(S/I(z,w)),

where the isomorphism is the composite of the GENUINE
pushforward-composition isomorphism with the original affine
quotient/structure-sheaf pushforward comparison.

This is a literal isomorphism of sheaves of modules ON X_ℂ,
not only an abstract affine ℂ-vector-space equivalence.
It works for the nonreduced collision fibre.

Global relative length-two divisor over Sym²(X), common-open
restriction/naturality and arithmetic determinant cohomology
remain separate; none is a premise to this one-curve map.
No compilation performed by request.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ) (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (z w : ℂ)
  (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
  (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)

/-- The original geometric affine-open inclusion is an
honest scheme morphism, not a chosen equivalence of rings. -/
def complexFibreOriginalDoublePointAffineOpenInclusion :
    Spec (CommRingCat.of (ComplexFibreOpenSectionRing C σ W)) ⟶
      complexFibre C σ :=
  (complexFibreOriginalDoublePoint_open_isAffine
    C σ hSmooth p W a hW).fromSpec

/-- The quotient sheaf on the ORIGINAL complex curve obtained by
pushing the true affine S/I module sheaf forward along the actual
affine-open embedding. -/
abbrev complexFibreOriginalDoublePointCurveQuotientSheaf :=
  (Scheme.Modules.pushforward
    (complexFibreOriginalDoublePointAffineOpenInclusion
      C σ hSmooth p W a hW)).obj
    (complexFibreOriginalDoublePointQuotientSheaf
      C σ hSmooth p W i a hW r z w hz hw)

/-- The REAL original double-point structure sheaf pushed onto
the original complex-fibre curve by the actual immersion. -/
abbrev complexFibreOriginalDoublePointCurveStructurePushforward :=
  (Scheme.Modules.pushforward
    (complexFibreOriginalDoublePointIntoCurve
      C σ hSmooth p W i a hW r z w hz hw)).obj
    (SheafOfModules.unit
      (Spec (CommRingCat.of
        (ComplexFibreOriginalDoublePointAlgebra z w))).ringCatSheaf)

/-- This sheaf isomorphism is forced by the two ACTUAL original
scheme morphisms and Mathlib's functorial pushforward composition.
It identifies the original local quotient SHEAF ON THE ORIGINAL
CURVE with the true doubled-point structure sheaf's pushforward. -/
def complexFibreOriginalDoublePointCurvePushforwardIso :
    complexFibreOriginalDoublePointCurveStructurePushforward
      C σ hSmooth p W i a hW r z w hz hw ≅
    complexFibreOriginalDoublePointCurveQuotientSheaf
      C σ hSmooth p W i a hW r z w hz hw := by
  let f := complexFibreOriginalDoublePointClosedImmersion
    C σ hSmooth p W i a hW r z w hz hw
  let g := complexFibreOriginalDoublePointAffineOpenInclusion
    C σ hSmooth p W a hW
  let M := SheafOfModules.unit
    (Spec (CommRingCat.of
      (ComplexFibreOriginalDoublePointAlgebra z w))).ringCatSheaf
  change (Scheme.Modules.pushforward (f ≫ g)).obj M ≅
    (Scheme.Modules.pushforward g).obj
      (complexFibreOriginalDoublePointQuotientSheaf
        C σ hSmooth p W i a hW r z w hz hw)
  exact
    ((Scheme.Modules.pushforwardComp f g).app M).symm ≪≫
      (Scheme.Modules.pushforward g).mapIso
        (complexFibreOriginalDoublePointStructurePushforwardIso
          C σ hSmooth p W i a hW r z w hz hw)

end ArithCoh.Archimedean
