import RequestProject.Archimedean.ComplexFibreOriginalSymmetricChartGeometry
import RequestProject.Archimedean.AffineSchemePoint
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.Integral

/-!
# TRUE original curve U×U affine algebra and its involutive invariant quotient

The previous source produced the genuine relative scheme
  B_U = U ×_(Spec ℂ) U,
where U is an ACTUAL affine open of the arbitrary original complex
curve, together with its original factor-swap involution τ_U.

This module proves, using the pinned scheme-affineness of fibre products,
that B_U is affine. Its true global structure-sheaf coordinate ring
A_U = Γ(B_U, O) then has the actual pullback automorphism induced by τ_U.
The automorphism is proved involutive from the REAL scheme equality,
and is ℂ-linear because τ_U preserves B_U→Spec ℂ.

Only after this ORIGINAL ring action has been produced do we apply the
generic invariant quadratic-integrality lemma, obtaining a genuine
Spec A_U→Spec(A_U^{τ_U}) integral morphism, with the actual coordinate
ring and no assumption U≅A¹ or diagonal reducedness.

This creates quotient CHART CANDIDATES for original U×U.
The existence of enough such U to cover all pairs and the quotient
overlap gluing remain separate, unproved mathematical gates.

Uncompiled proof candidate U. No Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (U : (complexFibre C σ).affineOpens)

/-- The original affine U×U is an ACTUAL affine scheme:
both U and Spec ℂ are affine, and affine morphisms are stable
under true fibre products. Not an arbitrary polynomial chart. -/
theorem complexFibreOriginalSymmetricOrderedChart_isAffine :
    IsAffine (complexFibreOriginalSymmetricOrderedChart C σ U) := by
  letI : IsAffine (complexFibreOriginalSymmetricChartCurve C σ U) := U.2
  letI : IsAffine (Spec (CommRingCat.of ℂ)) := inferInstance
  letI : IsAffineHom
      (complexFibreOriginalSymmetricChartCurveToBase C σ U) :=
    inferInstance
  infer_instance

/-- Structure morphism of this genuine original two-coordinate chart. -/
def complexFibreOriginalSymmetricOrderedChartToBase :
    complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      Spec (CommRingCat.of ℂ) :=
  complexFibreOriginalSymmetricOrderedChartFirst C σ U ≫
    complexFibreOriginalSymmetricChartCurveToBase C σ U

/-- The genuine chart-swap is over Spec ℂ. Hence it acts ℂ-linearly
on the true original affine coordinate algebra. -/
theorem complexFibreOriginalSymmetricOrderedChartSwap_overBase :
    complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫
      complexFibreOriginalSymmetricOrderedChartToBase C σ U =
    complexFibreOriginalSymmetricOrderedChartToBase C σ U := by
  rw [complexFibreOriginalSymmetricOrderedChartToBase, Category.assoc,
    complexFibreOriginalSymmetricOrderedChartSwap_first]
  exact (pullback.condition
    (complexFibreOriginalSymmetricChartCurveToBase C σ U)
    (complexFibreOriginalSymmetricChartCurveToBase C σ U)).symm

/-- The literal original structure-sheaf ring of U×U. -/
abbrev complexFibreOriginalSymmetricOrderedChartRing :=
  Γ(complexFibreOriginalSymmetricOrderedChart C σ U, ⊤)

/-- Actual ℂ-algebra from this exact original chart structure morphism. -/
noncomputable def complexFibreOriginalSymmetricOrderedChartAlgebra :
    Algebra ℂ (complexFibreOriginalSymmetricOrderedChartRing C σ U) :=
  affineSectionAlgebra (complexFibreOriginalSymmetricOrderedChartToBase C σ U) ⊤

/-- The REAL original scheme involution is a scheme ISOMORPHISM. -/
theorem complexFibreOriginalSymmetricOrderedChartSwap_isIso :
    IsIso (complexFibreOriginalSymmetricOrderedChartSwap C σ U) :=
  IsIso.mk ⟨complexFibreOriginalSymmetricOrderedChartSwap C σ U,
    complexFibreOriginalSymmetricOrderedChartSwap_involutive C σ U,
    complexFibreOriginalSymmetricOrderedChartSwap_involutive C σ U⟩

/-- The true original chart's global ring map is an actual ring
automorphism, not a chosen abstract ℂ[x₁,x₂] swap. -/
noncomputable def complexFibreOriginalSymmetricOrderedChartRingSwap :
    complexFibreOriginalSymmetricOrderedChartRing C σ U ≃+*
      complexFibreOriginalSymmetricOrderedChartRing C σ U := by
  let τ := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  letI : IsIso τ :=
    complexFibreOriginalSymmetricOrderedChartSwap_isIso C σ U
  exact RingEquiv.ofBijective τ.appTop.hom
    (by
      change Function.Bijective (τ.app ⊤).hom
      exact ConcreteCategory.bijective_of_isIso (τ.app ⊤))

/-- The affine coordinate involution squares to identity ON THE ACTUAL
original structure sheaf sections. -/
theorem complexFibreOriginalSymmetricOrderedChartRingSwap_involutive
    (a : complexFibreOriginalSymmetricOrderedChartRing C σ U) :
    complexFibreOriginalSymmetricOrderedChartRingSwap C σ U
      (complexFibreOriginalSymmetricOrderedChartRingSwap C σ U a) = a := by
  let τ := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  have hh : (τ ≫ τ).appTop.hom a = a := by
    rw [complexFibreOriginalSymmetricOrderedChartSwap_involutive]
    simp
  change τ.appTop.hom (τ.appTop.hom a) = a
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using hh

/-- The ACTUAL induced section-ring swap is an ℂ-ALGEBRA
automorphism; its scalar covariance follows from the original
commuting square over Spec ℂ, not from a fabricated action. -/
noncomputable def complexFibreOriginalSymmetricOrderedChartAlgSwap :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricOrderedChartRing C σ U ≃ₐ[ℂ]
      complexFibreOriginalSymmetricOrderedChartRing C σ U := by
  let f := complexFibreOriginalSymmetricOrderedChartToBase C σ U
  let τ := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  refine { complexFibreOriginalSymmetricOrderedChartRingSwap C σ U with
    commutes' := ?_ }
  intro c
  have hbase : τ ≫ f = f :=
    complexFibreOriginalSymmetricOrderedChartSwap_overBase C σ U
  have hscalar :
      affineSectionScalarMap f ⊤ ≫ τ.appTop =
        affineSectionScalarMap f ⊤ := by
    change
      ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop) ≫ τ.appTop =
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ f.appTop
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, hbase]
  change τ.appTop.hom ((affineSectionScalarMap f ⊤).hom c) =
    (affineSectionScalarMap f ⊤).hom c
  exact congrArg (fun g : CommRingCat.of ℂ ⟶
      Γ(complexFibreOriginalSymmetricOrderedChart C σ U, ⊤) =>
        g.hom c) hscalar

/-- TRUE integral quotient-chart morphism for the ORIGINAL
structure-sheaf coordinate ring, constructed after its actual
involutive scheme-geometric ring action. -/
noncomputable def complexFibreOriginalSymmetricOrderedChartInvariantSpecMap :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    Spec (CommRingCat.of (complexFibreOriginalSymmetricOrderedChartRing C σ U)) ⟶
      originalInvolutiveAffineQuotient
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact originalInvolutiveAffineQuotientMap
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)

/-- The ORIGINAL affine quotient-chart candidate is an
INTEGRAL scheme morphism, proved from the actual involution
on the actual U×U coordinate ring. It is not yet a *finite
locally free rank-two* quotient and is not a global Sym². -/
theorem complexFibreOriginalSymmetricOrderedChartInvariantSpecMap_isIntegral :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    IsIntegralHom
      (complexFibreOriginalSymmetricOrderedChartInvariantSpecMap C σ U) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact originalInvolutiveAffineQuotientMap_isIntegral
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    (complexFibreOriginalSymmetricOrderedChartRingSwap_involutive C σ U)

end ArithCoh.Archimedean
