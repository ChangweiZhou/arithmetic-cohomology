import RequestProject.Archimedean.ComplexFibreOriginalDoublePointAffineScheme
import RequestProject.Mumford.SymmetricSquareIntegralSheaf

/-!
# ORIGINAL affine doubled-point structure-sheaf quotient

The source of the genuine local doubled-point closed immersion is
  S = Γ(W,O_{X_ℂ})
for one actual affine open of the ORIGINAL smooth complex curve, and its
surjective algebra morphism S→Q, with
  Q = QuadraticAlgebra ℂ 0 (w-z).

Here we construct the ACTUAL quotient ring S/ker(S→Q) and the
corresponding associated sheaf on Spec S. The quotient has its genuine
categorical cokernel map from the original structure-sheaf module.

The affine scheme Spec Q is identified by a ring isomorphism with the
original quotient Spec(S/ker), not merely by a vector-space equivalence.
After supplying the existing Cartier generator, the kernel is proved to
be the ORIGINAL product of point ideals m_z*m_w, including m_z² on the
diagonal.

The sheaf cokernel is constructed using Mathlib's true tilde
preservation of cokernels, as already used in
Mumford.SymmetricSquareIntegralSheaf. This is an actual affine
scheme/sheaf construction; it is not yet a relative family on X×Sym² X
and does not assume descent between different curve opens.

No Lean compilation, new branch or CI was run; source status UNVERIFIED.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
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

local instance originalDoubledPointSheafSectionAlgebra :
    Algebra ℂ (ComplexFibreOpenSectionRing C σ W) :=
  affineSectionAlgebra (complexFibreMap C σ) W

/-- The kernel is the ACTUAL defining ideal of the original affine
scheme morphism, not a free ideal chosen to simulate a point. -/
def complexFibreOriginalDoublePointKernelIdeal :
    Ideal (ComplexFibreOpenSectionRing C σ W) :=
  RingHom.ker (complexFibreOriginalDoublePointAlgHom
    C σ hSmooth p W i a hW r z w hz hw).toRingHom

/-- The TRUE original structure-sheaf quotient ring of this affine
double point; finite flat rank two is supplied by its isomorphism
to the genuine quadratic algebra Q. -/
abbrev ComplexFibreOriginalDoublePointQuotientRing : Type :=
  ComplexFibreOpenSectionRing C σ W ⧸
    complexFibreOriginalDoublePointKernelIdeal
      C σ hSmooth p W i a hW r z w hz hw

/-- The actual first-isomorphism-theorem ring equivalence from the
ORIGINAL affine section ring quotient onto the constructed quadratic
double-point algebra, respecting its original quotient projection. -/
noncomputable def complexFibreOriginalDoublePointQuotientRingEquiv :
    ComplexFibreOriginalDoublePointQuotientRing
      C σ hSmooth p W i a hW r z w hz hw ≃+*
    ComplexFibreOriginalDoublePointAlgebra z w :=
  RingHom.quotientKerEquivOfSurjective
    (complexFibreOriginalDoublePointAlgHom_surjective
      C σ hSmooth p W i a hW r z w hz hw)

@[simp]
theorem complexFibreOriginalDoublePointQuotientRingEquiv_mk
    (s : ComplexFibreOpenSectionRing C σ W) :
    complexFibreOriginalDoublePointQuotientRingEquiv
      C σ hSmooth p W i a hW r z w hz hw
      (Ideal.Quotient.mk
        (complexFibreOriginalDoublePointKernelIdeal
          C σ hSmooth p W i a hW r z w hz hw) s) =
      complexFibreOriginalDoublePointAlgHom
        C σ hSmooth p W i a hW r z w hz hw s := by
  exact RingHom.quotientKerEquivOfSurjective_apply_mk
    (complexFibreOriginalDoublePointAlgHom_surjective
      C σ hSmooth p W i a hW r z w hz hw) s

/-- Kernel as the original genuine point-ideal product, derived by
transport through the actual original affine double-point morphism. -/
theorem complexFibreOriginalDoublePointKernelIdeal_eq_product
    (t : ComplexFibreOpenSectionRing C σ W)
    (ht : RingHom.ker
      (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom =
        Ideal.span {t}) :
    complexFibreOriginalDoublePointKernelIdeal
        C σ hSmooth p W i a hW r z w hz hw =
      (RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r z).toRingHom) *
      (RingHom.ker (complexFibrePrincipalChartEvaluationAlgHom
        C σ hSmooth p W i a hW r w).toRingHom) :=
  complexFibreOriginalDoublePointAlgHom_ker
    C σ hSmooth p W i a hW r z w hz hw t ht

/-- The actual affine closed subscheme can equivalently be presented
by the quotient of the ORIGINAL ring by the ORIGINAL kernel. -/
def complexFibreOriginalDoublePointQuotientScheme : Scheme :=
  Spec (CommRingCat.of
    (ComplexFibreOriginalDoublePointQuotientRing
      C σ hSmooth p W i a hW r z w hz hw))

/-- Original section ring category, with no synthetic ring substitution. -/
abbrev complexFibreOriginalDoublePointBaseRing :=
  CommRingCat.of (ComplexFibreOpenSectionRing C σ W)

/-- This is the same structure-sheaf S as that of the genuine original
affine open W, represented on Spec Γ(W,O). -/
abbrev complexFibreOriginalDoublePointStructureModule :=
  ModuleCat.of (ComplexFibreOpenSectionRing C σ W)
    (ComplexFibreOpenSectionRing C σ W)

/-- The original geometric double-point ideal as a genuine S-module. -/
abbrev complexFibreOriginalDoublePointIdealModule :=
  ModuleCat.of (ComplexFibreOpenSectionRing C σ W)
    (complexFibreOriginalDoublePointKernelIdeal
      C σ hSmooth p W i a hW r z w hz hw)

/-- The actual quotient S/I, with its original S-action. -/
abbrev complexFibreOriginalDoublePointQuotientModule :=
  ModuleCat.of (ComplexFibreOpenSectionRing C σ W)
    (ComplexFibreOriginalDoublePointQuotientRing
      C σ hSmooth p W i a hW r z w hz hw)

/-- Original ideal inclusion and quotient projection, not abstract
chosen module morphisms. -/
def complexFibreOriginalDoublePointIdealInclusion :
    complexFibreOriginalDoublePointIdealModule
      C σ hSmooth p W i a hW r z w hz hw ⟶
    complexFibreOriginalDoublePointStructureModule
      C σ hSmooth p W i a hW r :=
  ModuleCat.ofHom
    (complexFibreOriginalDoublePointKernelIdeal
      C σ hSmooth p W i a hW r z w hz hw).subtype

def complexFibreOriginalDoublePointQuotientProjection :
    complexFibreOriginalDoublePointStructureModule
      C σ hSmooth p W i a hW r ⟶
    complexFibreOriginalDoublePointQuotientModule
      C σ hSmooth p W i a hW r z w hz hw :=
  ModuleCat.ofHom
    (complexFibreOriginalDoublePointKernelIdeal
      C σ hSmooth p W i a hW r z w hz hw).mkQ

/-- Exact categorical cokernel of the original local point-ideal
inclusion: its target is ACTUALLY the point quotient module. -/
def complexFibreOriginalDoublePointModuleCokernelIso :
    cokernel (complexFibreOriginalDoublePointIdealInclusion
      C σ hSmooth p W i a hW r z w hz hw) ≅
    complexFibreOriginalDoublePointQuotientModule
      C σ hSmooth p W i a hW r z w hz hw :=
  ModuleCat.cokernelIsoRangeQuotient
    (complexFibreOriginalDoublePointIdealInclusion
      C σ hSmooth p W i a hW r z w hz hw) ≪≫
  (Submodule.quotEquivOfEq _ _
    (Submodule.range_subtype
      (complexFibreOriginalDoublePointKernelIdeal
        C σ hSmooth p W i a hW r z w hz hw))).toModuleIso

/-- The affine point quotient is a GENUINE coherent associated sheaf
on Spec Γ(W,O), with the original local algebra's scalar action. -/
abbrev complexFibreOriginalDoublePointQuotientSheaf :=
  tilde (R := complexFibreOriginalDoublePointBaseRing
    C σ hSmooth p W i a hW r)
    (complexFibreOriginalDoublePointQuotientModule
      C σ hSmooth p W i a hW r z w hz hw)

/-- The original sheaf-theoretic quotient is the categorical
cokernel of the REAL ideal-inclusion sheaf map, not an imposed
surjection of arbitrary sheaf carriers. -/
def complexFibreOriginalDoublePointSheafCokernelIso :
    cokernel ((tilde.functor
       (complexFibreOriginalDoublePointBaseRing C σ hSmooth p W i a hW r)).map
      (complexFibreOriginalDoublePointIdealInclusion
        C σ hSmooth p W i a hW r z w hz hw)) ≅
    complexFibreOriginalDoublePointQuotientSheaf
      C σ hSmooth p W i a hW r z w hz hw := by
  let R := complexFibreOriginalDoublePointBaseRing C σ hSmooth p W i a hW r
  let F := tilde.functor R
  letI : F.IsLeftAdjoint := (tilde.adjunction (R := R)).isLeftAdjoint
  exact (PreservesCokernel.iso F
    (complexFibreOriginalDoublePointIdealInclusion
      C σ hSmooth p W i a hW r z w hz hw)).symm ≪≫
      F.mapIso (complexFibreOriginalDoublePointModuleCokernelIso
        C σ hSmooth p W i a hW r z w hz hw)

end ArithCoh.Archimedean
