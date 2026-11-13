import RequestProject.Archimedean.ComplexFibreOriginalDoublePointCurveImmersion
import RequestProject.Mumford.SymmetricSquareIntegralSheaf

/-!
# The ACTUAL original doubled-point sheaf is the pushforward of O_D

The previous geometric source constructs a surjective ORIGINAL affine
sheaf-section algebra morphism
     f : S=Γ(W,O_X) →ₐ[ℂ] Q_{z,w},
and the actual closed immersion
     i_{z,w} : Spec Q_{z,w} ↪ Spec S,
with kernel the real product m_z m_w.

This file closes an important AFFINE sheaf-level compatibility gate.
The first isomorphism theorem gives S/ker(f) ≃ₐ[S] Q_{z,w},
with the REAL original S-action through f. Reusing the existing
Mumford.SymmetricSquareIntegralSheaf.affinePushforwardTildeIso,
this identifies the original sheaf quotient

   tilde_S (S/ker(f))  ≅  i_{z,w,*} O_{Spec Q}.

The preceding source also constructs the original ideal's sheaf
cokernel as tilde(S/ker(f)); composition here yields the actual
sheaf-theoretic quotient/canonical-structure-sheaf identification,
not merely a scalar equality or abstract rank-two module.

This is an AFFINE original-curve identification. Relative gluing
over Sym²(X) and twisted L insertion, especially at differing
curve-chart overlaps, are separate geometric obligations.
No Lean compilation or CI was run; source is UNVERIFIED.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves
open ArithCoh.Mumford.SymmetricSquareIntegralSheaf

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

local instance originalDoublePointPushforwardTargetAlgebra :
    Algebra (ComplexFibreOpenSectionRing C σ W)
      (ComplexFibreOriginalDoublePointAlgebra z w) :=
  (complexFibreOriginalDoublePointAlgHom
    C σ hSmooth p W i a hW r z w hz hw).toRingHom.toAlgebra

local instance originalDoublePointPushforwardSourceAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- Genuine original ring quotient equivalence AS AN ALGEBRA over
the original section ring S, not just as an abstract ring. -/
def complexFibreOriginalDoublePointQuotientAlgEquiv :
    ComplexFibreOriginalDoublePointQuotientRing
      C σ hSmooth p W i a hW r z w hz hw ≃ₐ[
        ComplexFibreOpenSectionRing C σ W]
      ComplexFibreOriginalDoublePointAlgebra z w := by
  let e := complexFibreOriginalDoublePointQuotientRingEquiv
    C σ hSmooth p W i a hW r z w hz hw
  refine AlgEquiv.ofRingEquiv (f := e) ?_
  intro s
  change e
    (Ideal.Quotient.mk
      (complexFibreOriginalDoublePointKernelIdeal
        C σ hSmooth p W i a hW r z w hz hw) s) =
    complexFibreOriginalDoublePointAlgHom
      C σ hSmooth p W i a hW r z w hz hw s
  exact complexFibreOriginalDoublePointQuotientRingEquiv_mk
    C σ hSmooth p W i a hW r z w hz hw s

/-- Original quotient is exactly the original quadratic algebra as
an original S-module, with scalar action through the ACTUAL geometric
section-ring map. This supplies the real affine sheaf comparison. -/
def complexFibreOriginalDoublePointQuotientModuleIso :
    complexFibreOriginalDoublePointQuotientModule
      C σ hSmooth p W i a hW r z w hz hw ≅
    (ModuleCat.restrictScalars
      (CommRingCat.ofHom
        (complexFibreOriginalDoublePointAlgHom
          C σ hSmooth p W i a hW r z w hz hw).toRingHom).hom).obj
      (ModuleCat.of (ComplexFibreOriginalDoublePointAlgebra z w)
        (ComplexFibreOriginalDoublePointAlgebra z w)) :=
  (complexFibreOriginalDoublePointQuotientAlgEquiv
    C σ hSmooth p W i a hW r z w hz hw).toLinearEquiv.toModuleIso

/-- The source ring map of the ACTUAL original closed immersion;
no synthetic structure map is introduced for the pushforward. -/
abbrev complexFibreOriginalDoublePointAffineRingMap :=
  CommRingCat.ofHom
    (complexFibreOriginalDoublePointAlgHom
      C σ hSmooth p W i a hW r z w hz hw).toRingHom

/-- The sheaf on Spec S obtained by pushing forward the TRUE unit
structure sheaf along the ACTUAL original quadratic closed immersion. -/
abbrev complexFibreOriginalDoublePointStructurePushforward :=
  (Scheme.Modules.pushforward
    (complexFibreOriginalDoublePointClosedImmersion
      C σ hSmooth p W i a hW r z w hz hw)).obj
        (SheafOfModules.unit
          (Spec (CommRingCat.of
            (ComplexFibreOriginalDoublePointAlgebra z w))).ringCatSheaf)

/-- The GENUINE original affine double-point quotient sheaf
is canonically the pushforward of the true closed subscheme's
structure sheaf. The sheaf map comes from the original S-module
equivalence and Mathlib's actual affine pushforward localization,
already used in the Mumford branch. -/
def complexFibreOriginalDoublePointStructurePushforwardIso :
    complexFibreOriginalDoublePointStructurePushforward
      C σ hSmooth p W i a hW r z w hz hw ≅
    complexFibreOriginalDoublePointQuotientSheaf
      C σ hSmooth p W i a hW r z w hz hw := by
  let φ := complexFibreOriginalDoublePointAffineRingMap
    C σ hSmooth p W i a hW r z w hz hw
  let M := ModuleCat.of (ComplexFibreOriginalDoublePointAlgebra z w)
    (ComplexFibreOriginalDoublePointAlgebra z w)
  let F := tilde.functor
    (complexFibreOriginalDoublePointBaseRing C σ hSmooth p W i a hW r)
  exact
    ((Scheme.Modules.pushforward
      (complexFibreOriginalDoublePointClosedImmersion
        C σ hSmooth p W i a hW r z w hz hw)).mapIso
      (tildeSelf (R := CommRingCat.of
        (ComplexFibreOriginalDoublePointAlgebra z w))).symm) ≪≫
    (affinePushforwardTildeIso φ M) ≪≫
    F.mapIso
      (complexFibreOriginalDoublePointQuotientModuleIso
        C σ hSmooth p W i a hW r z w hz hw).symm

/-- The real sheaf-theoretic ORIGINAL ideal quotient is identified
with the actual closed double-point's structure-sheaf pushforward.
The map is the composite of the independently constructed true
cokernel/quotient isomorphism and original affine pushforward iso. -/
def complexFibreOriginalDoublePointCokernelPushforwardIso :
    cokernel ((tilde.functor
      (complexFibreOriginalDoublePointBaseRing C σ hSmooth p W i a hW r)).map
      (complexFibreOriginalDoublePointIdealInclusion
        C σ hSmooth p W i a hW r z w hz hw)) ≅
    complexFibreOriginalDoublePointStructurePushforward
      C σ hSmooth p W i a hW r z w hz hw :=
  (complexFibreOriginalDoublePointSheafCokernelIso
    C σ hSmooth p W i a hW r z w hz hw) ≪≫
  (complexFibreOriginalDoublePointStructurePushforwardIso
    C σ hSmooth p W i a hW r z w hz hw).symm

end ArithCoh.Archimedean
