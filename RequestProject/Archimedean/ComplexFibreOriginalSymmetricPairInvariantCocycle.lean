import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairInvariantRestriction
import Mathlib.AlgebraicGeometry.Restrict

/-!
# TRUE original affine product-chart restriction has a strict triple cocycle

The previous iteration built equivariant original scheme restrictions
 B_U→B_V for nested actual original curve affine opens U⊆V
and algebra homomorphisms on their ACTUAL fixed rings.

We now prove the genuine functoriality (identity and triples):
- the two original scheme restrictions B_U→B_W compose on BOTH
  true projective curve coordinates;
- the literal original structure-sheaf pullback on Γ(B,O) composes
  contravariantly;
- the actual invariant-subalgebra restriction maps compose as
  genuine C-algebra homomorphisms, without choosing affine-line
  polynomial presentations or a coordinate-dependent normalization.

Mathlib already proves `Scheme.homOfLE_homOfLE`; this source reuses
that exact result for real U⊆V⊆W. This is the *nested-chart*
1-cocycle prerequisite of global symmetric-square gluing.
Neither arbitrary non-nested chart overlap nor localization
of invariant subalgebras has been constructed.

No compiler/CI or source-level axiom assertion.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

universe u v w z

/-- The canonical fixed-subalgebra restriction is functorial for
TWO genuinely equivariant algebra maps. This is an equality of
maps of actual fixed rings, not just pointwise values. -/
theorem originalInvolutiveFixedSubalgebra_map_comp
    {k : Type u} {A : Type v} {B : Type w} {D : Type z}
    [CommRing k] [CommRing A] [CommRing B] [CommRing D]
    [Algebra k A] [Algebra k B] [Algebra k D]
    (τA : A ≃ₐ[k] A) (τB : B ≃ₐ[k] B) (τD : D ≃ₐ[k] D)
    (φ : A →ₐ[k] B) (ψ : B →ₐ[k] D)
    (hφ : ∀ a, φ (τA a) = τB (φ a))
    (hψ : ∀ b, ψ (τB b) = τD (ψ b)) :
    originalInvolutiveFixedSubalgebra_map τA τD (ψ.comp φ)
        (by intro a; simp [hφ, hψ]) =
      (originalInvolutiveFixedSubalgebra_map τB τD ψ hψ).comp
        (originalInvolutiveFixedSubalgebra_map τA τB φ hφ) := by
  apply AlgHom.ext
  intro a
  apply Subtype.ext
  rfl

theorem originalInvolutiveFixedSubalgebra_map_id
    {k : Type u} {A : Type v}
    [CommRing k] [CommRing A] [Algebra k A]
    (τ : A ≃ₐ[k] A) :
    originalInvolutiveFixedSubalgebra_map τ τ
        (AlgHom.id k A) (by intro a; rfl) =
      AlgHom.id k (originalInvolutiveFixedSubalgebra τ) := by
  apply AlgHom.ext
  intro a
  apply Subtype.ext
  rfl

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  {U V W : (complexFibre C σ).affineOpens}
  (hUV : U.1 ≤ V.1) (hVW : V.1 ≤ W.1)

/-- On the ORIGINAL U×U→W×W, the true scheme
restriction through V×V agrees with the direct restriction,
using the actual open-subscheme restriction cocycle. -/
theorem complexFibreOriginalSymmetricOrderedChartRestrict_comp :
    complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV ≫
      complexFibreOriginalSymmetricOrderedChartRestrict C σ hVW =
    complexFibreOriginalSymmetricOrderedChartRestrict C σ (hUV.trans hVW) := by
  apply pullback.hom_ext
  · calc
      (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV ≫
          complexFibreOriginalSymmetricOrderedChartRestrict C σ hVW) ≫
          complexFibreOriginalSymmetricOrderedChartFirst C σ W =
        (complexFibreOriginalSymmetricOrderedChartFirst C σ U ≫
          complexFibreOriginalSymmetricChartCurveRestrict C σ hUV) ≫
          complexFibreOriginalSymmetricChartCurveRestrict C σ hVW := by
            simp only [Category.assoc,
              complexFibreOriginalSymmetricOrderedChartRestrict_first]
      _ = complexFibreOriginalSymmetricOrderedChartFirst C σ U ≫
          complexFibreOriginalSymmetricChartCurveRestrict C σ
            (hUV.trans hVW) := by
            rw [← Category.assoc]
            exact congrArg (fun f =>
              complexFibreOriginalSymmetricOrderedChartFirst C σ U ≫ f)
              (Scheme.homOfLE_homOfLE (complexFibre C σ) hUV hVW)
      _ = complexFibreOriginalSymmetricOrderedChartRestrict C σ
            (hUV.trans hVW) ≫
          complexFibreOriginalSymmetricOrderedChartFirst C σ W :=
        (complexFibreOriginalSymmetricOrderedChartRestrict_first C σ
          (hUV.trans hVW)).symm
  · calc
      (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV ≫
          complexFibreOriginalSymmetricOrderedChartRestrict C σ hVW) ≫
          complexFibreOriginalSymmetricOrderedChartSecond C σ W =
        (complexFibreOriginalSymmetricOrderedChartSecond C σ U ≫
          complexFibreOriginalSymmetricChartCurveRestrict C σ hUV) ≫
          complexFibreOriginalSymmetricChartCurveRestrict C σ hVW := by
            simp only [Category.assoc,
              complexFibreOriginalSymmetricOrderedChartRestrict_second]
      _ = complexFibreOriginalSymmetricOrderedChartSecond C σ U ≫
          complexFibreOriginalSymmetricChartCurveRestrict C σ
            (hUV.trans hVW) := by
            rw [← Category.assoc]
            exact congrArg (fun f =>
              complexFibreOriginalSymmetricOrderedChartSecond C σ U ≫ f)
              (Scheme.homOfLE_homOfLE (complexFibre C σ) hUV hVW)
      _ = complexFibreOriginalSymmetricOrderedChartRestrict C σ
            (hUV.trans hVW) ≫
          complexFibreOriginalSymmetricOrderedChartSecond C σ W :=
        (complexFibreOriginalSymmetricOrderedChartRestrict_second C σ
          (hUV.trans hVW)).symm

/-- The actual ORIGINAL affine section algebra restrictions
obey the contravariant triple composition law on all ring elements.
This is not a chosen polynomial substitution. -/
theorem complexFibreOriginalSymmetricOrderedChartRestrictAlgHom_comp
    (a : complexFibreOriginalSymmetricOrderedChartRing C σ W) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ W
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricOrderedChartRestrictAlgHom C σ
        (hUV.trans hVW) a =
      complexFibreOriginalSymmetricOrderedChartRestrictAlgHom C σ hUV
        (complexFibreOriginalSymmetricOrderedChartRestrictAlgHom C σ hVW a) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ W
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  have h := congrArg (fun f :
      complexFibreOriginalSymmetricOrderedChart C σ U ⟶
        complexFibreOriginalSymmetricOrderedChart C σ W =>
      f.appTop.hom a)
      (complexFibreOriginalSymmetricOrderedChartRestrict_comp C σ hUV hVW)
  simpa only [complexFibreOriginalSymmetricOrderedChartRestrictAlgHom,
    affineSectionPullbackAlgHom_apply,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h.symm

/-- This is the strict TRIPLE COCYCLE of the ACTUAL
original involution-fixed coordinate ring restrictions.

It is a genuine algebra-homomorphism equality and is the
functoriality gate for the future quotient sheaf. The
remaining gap is arbitrary overlaps and invariant-localization. -/
theorem complexFibreOriginalSymmetricPairInvariantRestriction_comp :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ W
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricPairInvariantRestriction C σ
        (hUV.trans hVW) =
      (complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV).comp
        (complexFibreOriginalSymmetricPairInvariantRestriction C σ hVW) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ W
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  apply AlgHom.ext
  intro a
  apply Subtype.ext
  exact complexFibreOriginalSymmetricOrderedChartRestrictAlgHom_comp
    C σ hUV hVW (a : complexFibreOriginalSymmetricOrderedChartRing C σ W)

end ArithCoh.Archimedean
