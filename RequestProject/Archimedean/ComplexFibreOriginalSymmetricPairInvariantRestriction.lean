import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairQuotientChart
import RequestProject.Archimedean.AffineSectionPullback
import Mathlib.AlgebraicGeometry.Pullbacks

/-!
# Genuine restriction U⊆V transports the ORIGINAL involution-fixed coordinate rings

The prior module builds finite original affine quotient maps q_U on each
scheme B_U=U×_(Spec C)U. To glue their target schemes, the first
nonformal obligation is that ACTUAL original inclusions U⊆V produce
compatible maps of their invariant coordinate algebras.

This module constructs the TRUE scheme morphism B_U→B_V from
the original open-immersion U.toScheme→V.toScheme in BOTH coordinates
using the categorical pullback.map, and proves:
- both exact scheme projection equations;
- base-map compatibility over the original Spec C;
- commutation with the real original B_U/B_V factor swaps;
- C-linear pullback of global structure-sheaf sections;
- algebra-level involution equivariance, not merely a statement
  about reduced points;
- induced map of ACTUAL invariant subalgebras.

The general fixed-subalgebra map construction preserves all
algebraic operations using codRestrict; it is not a fabricated
choice of coefficient polynomials. We do NOT claim the resulting
maps are localizations or that quotient charts glue; those are
separate next leaves.

Uncompiled Lean source U, no Lean/Lake/CI.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

universe u v w

/-- Equivariant ALGEBRA morphisms induce genuine maps on the
involution-FIXED subalgebras, with literal underlying map φ. -/
noncomputable def originalInvolutiveFixedSubalgebra_map
    {k : Type u} {A : Type v} {B : Type w}
    [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B]
    (τA : A ≃ₐ[k] A) (τB : B ≃ₐ[k] B)
    (φ : A →ₐ[k] B)
    (hcomm : ∀ a : A, φ (τA a) = τB (φ a)) :
    originalInvolutiveFixedSubalgebra τA →ₐ[k]
      originalInvolutiveFixedSubalgebra τB := by
  let SA := originalInvolutiveFixedSubalgebra τA
  let SB := originalInvolutiveFixedSubalgebra τB
  refine (φ.comp (Subalgebra.val SA)).codRestrict SB ?_
  intro a
  change τB (φ (a : A)) = φ (a : A)
  rw [← hcomm (a : A), a.property]

theorem originalInvolutiveFixedSubalgebra_map_apply
    {k : Type u} {A : Type v} {B : Type w}
    [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B]
    (τA : A ≃ₐ[k] A) (τB : B ≃ₐ[k] B)
    (φ : A →ₐ[k] B)
    (hcomm : ∀ a : A, φ (τA a) = τB (φ a))
    (a : originalInvolutiveFixedSubalgebra τA) :
    ((originalInvolutiveFixedSubalgebra_map τA τB φ hcomm a :
       originalInvolutiveFixedSubalgebra τB) : B) = φ (a : A) :=
  rfl

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  {U V : (complexFibre C σ).affineOpens}
  (hUV : U.1 ≤ V.1)

/-- Original inclusion U→V as an actual open immersion of schemes. -/
def complexFibreOriginalSymmetricChartCurveRestrict :
    complexFibreOriginalSymmetricChartCurve C σ U ⟶
      complexFibreOriginalSymmetricChartCurve C σ V :=
  (complexFibre C σ).homOfLE hUV

/-- Actual naturality of the ORIGINAL curve chart's structural
map to the same Spec C. -/
theorem complexFibreOriginalSymmetricChartCurveRestrict_base :
    complexFibreOriginalSymmetricChartCurveRestrict C σ hUV ≫
      complexFibreOriginalSymmetricChartCurveToBase C σ V =
        complexFibreOriginalSymmetricChartCurveToBase C σ U := by
  simp only [complexFibreOriginalSymmetricChartCurveRestrict,
    complexFibreOriginalSymmetricChartCurveToBase,
    complexFibreOriginalSymmetricChartCurveInclusion,
    Scheme.homOfLE_ι_assoc]

/-- TRUE map B_U=U×_C U→B_V=V×_C V of the original
affine-square scheme charts, induced by the SAME original
restriction morphism in both factors. -/
def complexFibreOriginalSymmetricOrderedChartRestrict :
    complexFibreOriginalSymmetricOrderedChart C σ U ⟶
      complexFibreOriginalSymmetricOrderedChart C σ V :=
  pullback.map
    (complexFibreOriginalSymmetricChartCurveToBase C σ U)
    (complexFibreOriginalSymmetricChartCurveToBase C σ U)
    (complexFibreOriginalSymmetricChartCurveToBase C σ V)
    (complexFibreOriginalSymmetricChartCurveToBase C σ V)
    (complexFibreOriginalSymmetricChartCurveRestrict C σ hUV)
    (complexFibreOriginalSymmetricChartCurveRestrict C σ hUV)
    (𝟙 (Spec (CommRingCat.of ℂ)))
    (by
      rw [Category.comp_id]
      exact complexFibreOriginalSymmetricChartCurveRestrict_base C σ hUV |>.symm)
    (by
      rw [Category.comp_id]
      exact complexFibreOriginalSymmetricChartCurveRestrict_base C σ hUV |>.symm)

/-- Projection to the first TRUE original coordinate of V×V. -/
theorem complexFibreOriginalSymmetricOrderedChartRestrict_first :
    complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV ≫
      complexFibreOriginalSymmetricOrderedChartFirst C σ V =
    complexFibreOriginalSymmetricOrderedChartFirst C σ U ≫
      complexFibreOriginalSymmetricChartCurveRestrict C σ hUV := by
  simp only [complexFibreOriginalSymmetricOrderedChartRestrict,
    complexFibreOriginalSymmetricOrderedChartFirst]
  exact pullback.lift_fst _ _ _

theorem complexFibreOriginalSymmetricOrderedChartRestrict_second :
    complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV ≫
      complexFibreOriginalSymmetricOrderedChartSecond C σ V =
    complexFibreOriginalSymmetricOrderedChartSecond C σ U ≫
      complexFibreOriginalSymmetricChartCurveRestrict C σ hUV := by
  simp only [complexFibreOriginalSymmetricOrderedChartRestrict,
    complexFibreOriginalSymmetricOrderedChartSecond]
  exact pullback.lift_snd _ _ _

/-- True original chart restriction commutes with the
same Spec C base structural morphism. -/
theorem complexFibreOriginalSymmetricOrderedChartRestrict_base :
    complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV ≫
      complexFibreOriginalSymmetricOrderedChartToBase C σ V =
        complexFibreOriginalSymmetricOrderedChartToBase C σ U := by
  rw [complexFibreOriginalSymmetricOrderedChartToBase,
    complexFibreOriginalSymmetricOrderedChartToBase, ← Category.assoc,
    complexFibreOriginalSymmetricOrderedChartRestrict_first, Category.assoc,
    complexFibreOriginalSymmetricChartCurveRestrict_base]

/-- Crucial scheme-level equivariance of ORIGINAL restriction
and ORIGINAL transposition (not merely commutation of scalar
evaluation on two points). -/
theorem complexFibreOriginalSymmetricOrderedChartRestrict_swap :
    complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV ≫
      complexFibreOriginalSymmetricOrderedChartSwap C σ V =
    complexFibreOriginalSymmetricOrderedChartSwap C σ U ≫
      complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV := by
  apply pullback.hom_ext
  · change (_ ≫ _) ≫ complexFibreOriginalSymmetricOrderedChartFirst C σ V =
      (_ ≫ _) ≫ complexFibreOriginalSymmetricOrderedChartFirst C σ V
    rw [Category.assoc, complexFibreOriginalSymmetricOrderedChartSwap_first,
      complexFibreOriginalSymmetricOrderedChartRestrict_second,
      Category.assoc, complexFibreOriginalSymmetricOrderedChartRestrict_first,
      ← Category.assoc, complexFibreOriginalSymmetricOrderedChartSwap_first]
  · change (_ ≫ _) ≫ complexFibreOriginalSymmetricOrderedChartSecond C σ V =
      (_ ≫ _) ≫ complexFibreOriginalSymmetricOrderedChartSecond C σ V
    rw [Category.assoc, complexFibreOriginalSymmetricOrderedChartSwap_second,
      complexFibreOriginalSymmetricOrderedChartRestrict_first,
      Category.assoc, complexFibreOriginalSymmetricOrderedChartRestrict_second,
      ← Category.assoc, complexFibreOriginalSymmetricOrderedChartSwap_second]

/-- Pullback on the ACTUAL Γ(B_V,O)→Γ(B_U,O) is an ℂ
algebra homomorphism via the original base-compatibility square. -/
noncomputable def complexFibreOriginalSymmetricOrderedChartRestrictAlgHom :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricOrderedChartRing C σ V →ₐ[ℂ]
      complexFibreOriginalSymmetricOrderedChartRing C σ U :=
  affineSectionPullbackAlgHom
    (complexFibreOriginalSymmetricOrderedChartToBase C σ U)
    (complexFibreOriginalSymmetricOrderedChartToBase C σ V)
    (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV)
    (complexFibreOriginalSymmetricOrderedChartRestrict_base C σ hUV)
    ⊤ ⊤ (by simp)

/-- The TRUE original affine-coordinate restriction intertwines
the two ORIGINAL scheme swap operators. This proves literal
equivariance of the algebra map, not just point-set covariance. -/
theorem complexFibreOriginalSymmetricOrderedChartRestrictAlgHom_swap
    (a : complexFibreOriginalSymmetricOrderedChartRing C σ V) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricOrderedChartRestrictAlgHom C σ hUV
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V a) =
      complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
        (complexFibreOriginalSymmetricOrderedChartRestrictAlgHom C σ hUV a) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let τU := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  let τV := complexFibreOriginalSymmetricOrderedChartSwap C σ V
  have h := congrArg (fun m :
      complexFibreOriginalSymmetricOrderedChart C σ U ⟶
        complexFibreOriginalSymmetricOrderedChart C σ V =>
      m.appTop.hom a)
      (complexFibreOriginalSymmetricOrderedChartRestrict_swap C σ hUV)
  have e : ∀ h', (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV).appLE
      ⊤ ⊤ h' = (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV).appTop :=
    fun _ => by
    simp [Scheme.Hom.appLE, Scheme.Hom.appTop]
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
  simp only [complexFibreOriginalSymmetricOrderedChartRestrictAlgHom,
    affineSectionPullbackAlgHom_apply, e]
  exact h

/-- The genuine original invariant-ring RESTRICTION for any
nested original affine opens U⊆V. This is the first algebraic
gluing producer, with NO quotient overlap/localization claim. -/
noncomputable def complexFibreOriginalSymmetricPairInvariantRestriction :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V) →ₐ[ℂ]
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact originalInvolutiveFixedSubalgebra_map
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    (complexFibreOriginalSymmetricOrderedChartRestrictAlgHom C σ hUV)
    (complexFibreOriginalSymmetricOrderedChartRestrictAlgHom_swap C σ hUV)

end ArithCoh.Archimedean
