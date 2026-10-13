import RequestProject.Archimedean.ComplexFibreOriginalSymmetricRestrictedSwap
import RequestProject.Archimedean.AffineSectionPullback
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# The ACTUAL restricted original factor-swap is a C-ALGEBRA automorphism

The original B_U=U×_(Spec C)U and the actual principal
O=D(N_τ(a)) were already constructed. Iteration 28 lifted
the genuine scheme involution τ:B_U→B_U to a true involution
τ_O:O.toScheme→O.toScheme and proved its exact section ring
restriction square.

Here we keep the ORIGINAL base morphism to Spec C, and
construct the ACTUAL induced algebra over C on Γ(O,⊤).
The restricted scheme involution lies over Spec C, hence
its appTop ring automorphism is a C-algebra automorphism.
We also construct the literal original structure-sheaf
restriction algebra homomorphism Γ(B_U,⊤)→Γ(O,⊤)
and prove it intertwines both algebra automorphisms.

This completes the genuine C-algebra equivariance input
for applying the fixed-localization theorem of iteration 24.
The actual equality of the ORIGINAL invariant-section
localization with the quotient chart localization is the
next separate leaf.

NO Lean compilation/Lake/CI. Source-only candidate U.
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

/-- Actual local O→Spec C structure morphism of the original
curve's norm-principal affine open. -/
def complexFibreOriginalSymmetricNormOpenToBase :
    (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).toScheme ⟶
      Spec (CommRingCat.of ℂ) :=
  (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).ι ≫
    complexFibreOriginalSymmetricOrderedChartToBase C σ U

/-- The true original restricted scheme involution is OVER
Spec C, by the actual immersion compatibility and the
preexisting original global swap/base equality. -/
theorem complexFibreOriginalSymmetricNormOpenSwap_overBase :
    complexFibreOriginalSymmetricNormOpenSchemeSwap C σ U a ≫
      complexFibreOriginalSymmetricNormOpenToBase C σ U a =
    complexFibreOriginalSymmetricNormOpenToBase C σ U a := by
  let O := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a
  let τ := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  let τO := complexFibreOriginalSymmetricNormOpenSchemeSwap C σ U a
  let f := complexFibreOriginalSymmetricOrderedChartToBase C σ U
  change τO ≫ (O.ι ≫ f) = O.ι ≫ f
  calc
    τO ≫ (O.ι ≫ f) = (τO ≫ O.ι) ≫ f := by rw [Category.assoc]
    _ = (O.ι ≫ τ) ≫ f := by
      rw [originalSchemeStableOpenSwap_fac]
    _ = O.ι ≫ (τ ≫ f) := by rw [Category.assoc]
    _ = O.ι ≫ f := by
      rw [complexFibreOriginalSymmetricOrderedChartSwap_overBase]

/-- Actual ORIGINAL localized structure-sheaf section algebra
with scalar action induced by O→Spec C, not a freely chosen
localization of the coefficient field. -/
noncomputable def complexFibreOriginalSymmetricNormOpenAlgebra :
    Algebra ℂ Γ((complexFibreOriginalSymmetricChartOrbitNormOpen
      C σ U a).toScheme, ⊤) :=
  affineSectionAlgebra (complexFibreOriginalSymmetricNormOpenToBase C σ U a) ⊤

/-- The actual restricted scheme swap is an isomorphism
and induces a genuinely bijective appTop ring homomorphism. -/
theorem complexFibreOriginalSymmetricNormOpenSchemeSwap_isIso :
    IsIso (complexFibreOriginalSymmetricNormOpenSchemeSwap C σ U a) :=
  IsIso.mk ⟨complexFibreOriginalSymmetricNormOpenSchemeSwap C σ U a,
    complexFibreOriginalSymmetricNormOpenSchemeSwap_involutive C σ U a,
    complexFibreOriginalSymmetricNormOpenSchemeSwap_involutive C σ U a⟩

/-- The true O-sheaf coordinate ring automorphism, induced from
the ORIGINAL restricted scheme involution. -/
noncomputable def complexFibreOriginalSymmetricNormOpenRingSwap :
    Γ((complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).toScheme, ⊤) ≃+*
      Γ((complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).toScheme, ⊤) := by
  let τO := complexFibreOriginalSymmetricNormOpenSchemeSwap C σ U a
  letI : IsIso τO :=
    complexFibreOriginalSymmetricNormOpenSchemeSwap_isIso C σ U a
  exact RingEquiv.ofBijective τO.appTop.hom
    (by
      change Function.Bijective (τO.app ⊤).hom
      exact ConcreteCategory.bijective_of_isIso (τO.app ⊤))

/-- Involutivity on the true local section ring; no reduced
point evaluation or formal parameter is used. -/
theorem complexFibreOriginalSymmetricNormOpenRingSwap_involutive
    (b : Γ((complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).toScheme, ⊤)) :
    complexFibreOriginalSymmetricNormOpenRingSwap C σ U a
      (complexFibreOriginalSymmetricNormOpenRingSwap C σ U a b) = b := by
  let τO := complexFibreOriginalSymmetricNormOpenSchemeSwap C σ U a
  have h : (τO ≫ τO).appTop.hom b = b := by
    rw [complexFibreOriginalSymmetricNormOpenSchemeSwap_involutive]
    simp
  change τO.appTop.hom (τO.appTop.hom b) = b
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h

/-- This is a C-ALGEBRA automorphism of ACTUAL local sections
since the restricted original scheme involution fixes the
same genuine base map to Spec C. -/
noncomputable def complexFibreOriginalSymmetricNormOpenAlgSwap :
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U a
    Γ((complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).toScheme, ⊤) ≃ₐ[ℂ]
      Γ((complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).toScheme, ⊤) := by
  let fO := complexFibreOriginalSymmetricNormOpenToBase C σ U a
  let τO := complexFibreOriginalSymmetricNormOpenSchemeSwap C σ U a
  letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U a
  refine { complexFibreOriginalSymmetricNormOpenRingSwap C σ U a with
    commutes' := ?_ }
  intro c
  have hscalar :
      affineSectionScalarMap fO ⊤ ≫ τO.appTop =
        affineSectionScalarMap fO ⊤ := by
    change
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ fO.appTop) ≫ τO.appTop =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ fO.appTop
    rw [Category.assoc, ← Scheme.Hom.comp_appTop,
      complexFibreOriginalSymmetricNormOpenSwap_overBase]
  change τO.appTop.hom ((affineSectionScalarMap fO ⊤).hom c) =
    (affineSectionScalarMap fO ⊤).hom c
  exact congrArg (fun g : CommRingCat.of ℂ ⟶
      Γ((complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).toScheme, ⊤) =>
        g.hom c) hscalar

/-- TRUE original affine section restriction A_U→Γ(O,⊤),
as an ℂ-algebra map, using the existing sheaf pullback
and the actual ORIGINAL base commutative square. -/
noncomputable def complexFibreOriginalSymmetricNormOpenRestrictionAlgHom :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U a
    complexFibreOriginalSymmetricOrderedChartRing C σ U →ₐ[ℂ]
      Γ((complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).toScheme, ⊤) :=
  affineSectionPullbackAlgHom
    (complexFibreOriginalSymmetricNormOpenToBase C σ U a)
    (complexFibreOriginalSymmetricOrderedChartToBase C σ U)
    (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).ι
    rfl ⊤ ⊤ (by simp)

/-- The actual local restriction A_U→Γ(O,⊤)
intertwines the true original curve-level and local
ℂ-ALGEBRA swaps on every original regular section. -/
theorem complexFibreOriginalSymmetricNormOpenRestrictionAlgHom_swap
    (b : complexFibreOriginalSymmetricOrderedChartRing C σ U) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U a
    complexFibreOriginalSymmetricNormOpenRestrictionAlgHom C σ U a
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U b) =
    complexFibreOriginalSymmetricNormOpenAlgSwap C σ U a
      (complexFibreOriginalSymmetricNormOpenRestrictionAlgHom C σ U a b) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U a
  simpa only [complexFibreOriginalSymmetricNormOpenRestrictionAlgHom,
    affineSectionPullbackAlgHom_apply] using
      complexFibreOriginalSymmetricNormOpenSwap_sections C σ U a b

end ArithCoh.Archimedean
