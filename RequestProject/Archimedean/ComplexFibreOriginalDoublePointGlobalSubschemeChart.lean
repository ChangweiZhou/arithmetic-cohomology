import RequestProject.Archimedean.ComplexFibreOriginalDoublePointGlobalAffineComparison
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# The original local double point is ACTUALLY A CHART OF THE GLOBAL SUBSCHEME

This file connects the independent whole-curve ideal
    I_{p+q} := ker(p) * ker(q)
to the original analytic first-jet/quadratic affine model Q(z,w).

Previously proved on a genuine principal open W:
  (I_{p+q}).ideal W = ker(S→Q),
where S=Γ(W,O_original). Thus the actual first-isomorphism theorem
gives S/I(W) ≃+* Q.

Mathlib's original IdealSheafData.subschemeCover has a GENUINE open
immersion of each Spec(S/I(W)) into the whole-curve closed subscheme
D=(I_{p+q}).subscheme. Composing with the actual ring equivalence
produces the precise geometric map

  Spec Q(z,w) → D_{p+q}.

The proof identifies its composite D→X with the earlier REAL local
complex-curve double-point immersion Spec Q→X, using the exact
original scheme-theoretic quotient projection. Nothing is
postulated as a local/global comparison.

This is a FIXED PAIR construction: the relative family over Sym²(X)
still needs parameter-space gluing; no such family is claimed.
Uncompiled source.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
  (W : (complexFibre C σ).Opens)
  (i : W ≤ (complexFibreChosenChart C σ hSmooth p).affineOpen)
  (a : ComplexFibreChartSectionRing C σ hSmooth p)
  (hW : W = (complexFibre C σ).basicOpen a)
  (r : ComplexFibreAffinePoint C σ W)
  (z w : ℂ)
  (hz : z ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)
  (hw : w ∈ (complexFibrePrincipalChart C σ hSmooth p W i a hW r).target)

local instance originalGlobalDoubleAffineChartAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- This is the ACTUAL GLOBAL original closed subscheme at
the two original points induced by the same affine chart. -/
abbrev complexFibreOriginalChartedDoublePointIdeal :=
  complexFibreOriginalTwoPointGlobalIdeal C σ
    (complexFibreOriginalDoublePointFirst
      C σ hSmooth p W i a hW r z)
    (complexFibreOriginalDoublePointSecond
      C σ hSmooth p W i a hW r w)

/-- The original local quadratic closed scheme maps into the
whole-curve double point by the actual Mathlib SUBSCHEME OPEN COVER.
The local Cartier generator is the sole witness needed to
identify the original two point ideal evaluations on W. -/
def complexFibreOriginalDoublePointAffineToGlobalScheme
    (t : ComplexFibreOpenSectionRing C σ W)
    (ht : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    Spec (CommRingCat.of (ComplexFibreOriginalDoublePointAlgebra z w)) ⟶
      (complexFibreOriginalChartedDoublePointIdeal
        C σ hSmooth p W i a hW r z w).subscheme := by
  let I := complexFibreOriginalChartedDoublePointIdeal
    C σ hSmooth p W i a hW r z w
  let U : (complexFibre C σ).affineOpens :=
    ⟨W, complexFibreOriginalDoublePoint_open_isAffine
      C σ hSmooth p W a hW⟩
  let e := complexFibreOriginalDoublePointGlobalAffineQuotientEquiv
    C σ hSmooth p W i a hW r z w hz hw t ht
  exact Spec.map (CommRingCat.ofHom e.toRingHom) ≫
    I.subschemeCover.f U

/-- The comparison is COMPATIBLE WITH THE ACTUAL ORIGINAL
closed-immersion map all the way into the original complex curve.
It is equality of scheme morphisms, not a point-set bijection. -/
theorem complexFibreOriginalDoublePointAffineToGlobalScheme_fac
    (t : ComplexFibreOpenSectionRing C σ W)
    (ht : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    complexFibreOriginalDoublePointAffineToGlobalScheme
      C σ hSmooth p W i a hW r z w hz hw t ht ≫
    complexFibreOriginalTwoPointGlobalImmersion C σ
      (complexFibreOriginalDoublePointFirst
        C σ hSmooth p W i a hW r z)
      (complexFibreOriginalDoublePointSecond
        C σ hSmooth p W i a hW r w) =
    complexFibreOriginalDoublePointIntoCurve
      C σ hSmooth p W i a hW r z w hz hw := by
  let I := complexFibreOriginalChartedDoublePointIdeal
    C σ hSmooth p W i a hW r z w
  let U : (complexFibre C σ).affineOpens :=
    ⟨W, complexFibreOriginalDoublePoint_open_isAffine
      C σ hSmooth p W a hW⟩
  let e := complexFibreOriginalDoublePointGlobalAffineQuotientEquiv
    C σ hSmooth p W i a hW r z w hz hw t ht
  let F := complexFibreOriginalDoublePointAlgHom
    C σ hSmooth p W i a hW r z w hz hw
  have he :
      e.toRingHom.comp (Ideal.Quotient.mk (I.ideal U)) = F.toRingHom := by
    apply RingHom.ext
    intro s
    change e (Ideal.Quotient.mk (I.ideal U) s) = F s
    dsimp only [e, complexFibreOriginalDoublePointGlobalAffineQuotientEquiv]
    rw [RingEquiv.trans_apply, Ideal.quotEquivOfEq_mk,
      complexFibreOriginalDoublePointQuotientRingEquiv_mk]
  change (Spec.map (CommRingCat.ofHom e.toRingHom) ≫
      I.subschemeCover.f U) ≫ I.subschemeι =
    (Spec.map (CommRingCat.ofHom F.toRingHom) ≫ U.2.fromSpec)
  rw [Category.assoc, I.subschemeCover_map_subschemeι,
    I.glueDataObjι_ι, ← Category.assoc, ← Spec.map_comp]
  have he' :
      (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫
        CommRingCat.ofHom e.toRingHom =
      CommRingCat.ofHom F.toRingHom := by
    apply CommRingCat.hom_ext
    exact he
  rw [he']
  rfl

end ArithCoh.Archimedean
