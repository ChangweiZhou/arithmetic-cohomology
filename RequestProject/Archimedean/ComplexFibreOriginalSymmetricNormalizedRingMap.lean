import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientAwayNormalization
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricOriginalFixedLocalization
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# The actual normalized original quotient restriction preserves invariant coefficients

Iteration 32 produced an actual scheme map
  g : O=D_{B_U}(n) → Spec (S[1/n]),
where S=Γ(B_U)^τ and n=a τ(a)∈S. Its composite with
Spec(S[1/n])→Spec S is the ORIGINAL q_U restricted to O.

To compare g with the previously constructed local fixed-sheaf
algebra isomorphism of iteration 30, the FIRST necessary equality
is on the original invariant ring S, not merely on the quotient
points. This source does not postulate that comparison.

Define the actual normalized coefficient map
  φ : S[1/n] → Γ(O, O_O)
as the composite of the pinned ΓSpecIso inverse (loc element
to actual global section of its Spec) and the true g.appTop
pullback on structure-sheaf sections. From the genuine equality
of SCHEME morphisms g≫Spec(algebraMap S S[1/n])=O.ι≫q_U
and pinned ΓSpecIso_inv_naturality, derive

  φ(algebraMap S S[1/n] s) =
     (O.ι.appTop)(s : Γ(B_U))

for every ACTUAL invariant section s∈S.

The latter sheaf restriction is the very ring map used to
define the localized invariants in iteration 30. The full
localized ring-map comparison is a separate next leaf, obtained
by pinned IsLocalization.ringHom_ext once the relation above
has been established.

No Lean/Lake/CI; source-level candidate U.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)
  (a : complexFibreOriginalSymmetricOrderedChartRing C σ U)

/-- The actual structure-sheaf coefficient-ring map of the
ORIGINAL finite quotient q_U is LITERALLY inclusion
of its true original invariant subalgebra S⊆A_U.

This holds as equality of actual CommRingCat morphisms,
not merely pointwise on complex rational points. -/
theorem complexFibreOriginalSymmetricPairQuotientChart_coefficients :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
    let S := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    (Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫
      (complexFibreOriginalSymmetricPairQuotientChart C σ U).appTop =
        CommRingCat.ofHom (Subalgebra.val S).toRingHom := by
  let B := complexFibreOriginalSymmetricOrderedChart C σ U
  letI : IsAffine B :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let A := complexFibreOriginalSymmetricOrderedChartRing C σ U
  let S := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let incl : CommRingCat.of S ⟶ CommRingCat.of A :=
    CommRingCat.ofHom (Subalgebra.val S).toRingHom
  change (Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫
    (B.isoSpec.hom ≫ Spec.map incl).appTop = incl
  rw [Scheme.Hom.comp_appTop, ← Category.assoc]
  rw [← Scheme.ΓSpecIso_inv_naturality incl]
  change (incl ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).inv) ≫
      B.toSpecΓ.appTop = incl
  rw [Scheme.toSpecΓ_appTop]
  simp

/-- ACTUAL ring map from the localized original invariant
coefficient ring S[1/n] to the TRUE regular functions on
the original norm-principal scheme open O, obtained from
the exact original geometric restricted quotient morphism. -/
noncomputable def complexFibreOriginalSymmetricNormAwayActualRingMap :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let S := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
    Localization.Away n →+*
      Γ((complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).toScheme, ⊤) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let S := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
  exact ((Scheme.ΓSpecIso (CommRingCat.of (Localization.Away n))).inv ≫
    (complexFibreOriginalSymmetricNormOpenToQuotientAway C σ U a).appTop).hom

/-- First exact normalization: the actual original
localized quotient-map ring hom φ restricts on S to
the TRUE original sheaf restriction of the same
invariant coefficient, using the original q_U.

This is the missing map agreement on ORIGINAL S; it is
not an assumed uniqueness of localization. -/
theorem complexFibreOriginalSymmetricNormAwayActualRingMap_onInvariant
    (s : letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let S := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
    complexFibreOriginalSymmetricNormAwayActualRingMap C σ U a
      (algebraMap S (Localization.Away n) s) =
      (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).ι.appTop.hom
        (s : complexFibreOriginalSymmetricOrderedChartRing C σ U) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let S := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
  let O := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a
  let g := complexFibreOriginalSymmetricNormOpenToQuotientAway C σ U a
  let q := complexFibreOriginalSymmetricPairQuotientChart C σ U
  let f : CommRingCat.of S ⟶ CommRingCat.of (Localization.Away n) :=
    CommRingCat.ofHom (algebraMap S (Localization.Away n))
  have hfac : g ≫ Spec.map f = O.ι ≫ q :=
    complexFibreOriginalSymmetricNormOpenToQuotientAway_fac C σ U a
  have happ := congrArg
    (fun h : O.toScheme ⟶ Spec (CommRingCat.of S) =>
      ((Scheme.ΓSpecIso (CommRingCat.of S)).inv ≫ h.appTop).hom s) hfac
  have hCoeffs :=
    complexFibreOriginalSymmetricPairQuotientChart_coefficients C σ U
  -- Both expressions now use actual pullback on scheme structure sheaves.
  -- Naturality identifies the left coefficient map with the
  -- localized source ring map; q_U's coefficient comparison
  -- identifies the right coefficient map with inclusion S↪A_U.
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    ← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality f,
    hCoeffs] using happ

end ArithCoh.Archimedean
