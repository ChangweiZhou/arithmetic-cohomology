import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedNormEquivariance
import RequestProject.Archimedean.AffineSectionPullback
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Equivariant original localized Γ-isomorphism and the SAME fixed-subalgebra equivalence

The original Faltings symmetric-square charts are the actual schemes
 B_U = U ×_(Spec ℂ) U and B_V = V ×_(Spec ℂ) V.
For original U⊆V and an actual regular section v on B_V, set
 n_V = v · τ_V(v) and n_U = r_UV*(n_V), and let
 O_U = D_B_U(n_U), O_V = D_B_V(n_V).

Iteration 39 produced the genuine original scheme isomorphism
 r_n : O_U → O_V when O_V⊆image(B_U→B_V).
Iteration 40 proved the exact scheme-swap equation
 r_n≫τ_V,n = τ_U,n≫r_n and its literal Γ-section equality.

Here the REAL local structure morphisms O_U,O_V→Spec ℂ
are compared and the actual original sheaf restriction
 r_n.appTop : Γ(O_V,O) → Γ(O_U,O)
is constructed as a ℂ-algebra map. Under the SAME genuine
image-containment hypothesis it is bijective because r_n
is the original scheme isomorphism; it therefore gives a
genuine ℂ-algebra equivalence.

A generic algebraic lemma restricts an equivariant ALGEBRA
equivalence to the actual fixed SUBALGEBRAS, using its literal
inverse and the original intertwining equation. The resulting
fixed-ring equivalence is applied to these very same original
localized sheaf carriers, with nilpotents retained.

This is the source-level S2b-D2 local fixed-ring producer.
It does not prove the quotient transition t_n is an isomorphism:
that requires transporting this equivalence through the
previous original normalized fixed-localization comparisons.

No Lean/Lake/CI was run; U source candidate only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

universe u v w

/-- The true fixed subalgebra construction preserves
EQUIVARIANT algebra equivalences, with no reducedness,
domain or 2-invertibility condition. -/
noncomputable def originalInvolutiveFixedSubalgebra_equiv
    {k : Type u} {A : Type v} {B : Type w}
    [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B]
    (τA : A ≃ₐ[k] A) (τB : B ≃ₐ[k] B)
    (φ : A ≃ₐ[k] B)
    (hφ : ∀ a : A, φ (τA a) = τB (φ a)) :
    originalInvolutiveFixedSubalgebra τA ≃ₐ[k]
      originalInvolutiveFixedSubalgebra τB := by
  let f : originalInvolutiveFixedSubalgebra τA →ₐ[k]
      originalInvolutiveFixedSubalgebra τB :=
    originalInvolutiveFixedSubalgebra_map τA τB φ.toAlgHom hφ
  apply AlgEquiv.ofBijective f
  constructor
  · intro x y h
    apply Subtype.ext
    apply φ.injective
    exact congrArg Subtype.val h
  · intro y
    let x : A := φ.symm (y : B)
    have hx : τA x = x := by
      apply φ.injective
      calc
        φ (τA x) = τB (φ x) := hφ x
        _ = τB (y : B) := by simp [x]
        _ = (y : B) := y.property
        _ = φ x := by simp [x]
    refine ⟨⟨x,hx⟩, ?_⟩
    apply Subtype.ext
    change φ x = (y : B)
    simp [x, f]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  {U V : (complexFibre C σ).affineOpens}
  (hUV : U.1 ≤ V.1)
  (v : complexFibreOriginalSymmetricOrderedChartRing C σ V)

/-- The genuine restriction O_U→O_V is OVER Spec ℂ:
both base maps are the original complex-curve structure
maps, not independently supplied scalar actions. -/
theorem complexFibreOriginalSymmetricNestedNormSourceMap_overBase :
    complexFibreOriginalSymmetricNestedNormSourceMap C σ hUV v ≫
      complexFibreOriginalSymmetricNormOpenToBase C σ V v =
    complexFibreOriginalSymmetricNormOpenToBase C σ U
      (complexFibreOriginalSymmetricRestrictedSection C σ hUV v) := by
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let rO := complexFibreOriginalSymmetricNestedNormSourceMap C σ hUV v
  let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
  let OU := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U u
  let OV := complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v
  let fU := complexFibreOriginalSymmetricOrderedChartToBase C σ U
  let fV := complexFibreOriginalSymmetricOrderedChartToBase C σ V
  change rO ≫ (OV.ι ≫ fV) = OU.ι ≫ fU
  calc
    rO ≫ (OV.ι ≫ fV) = (rO ≫ OV.ι) ≫ fV := by rw [Category.assoc]
    _ = (OU.ι ≫ r) ≫ fV := by rw [originalSchemePullbackOpenMap_fac]
    _ = OU.ι ≫ (r ≫ fV) := by rw [Category.assoc]
    _ = OU.ι ≫ fU := by
      rw [complexFibreOriginalSymmetricOrderedChartRestrict_base C σ hUV]

/-- Literal ORIGINAL Γ(O_V)→Γ(O_U) restriction, with
the actual original complex scalar structures. -/
noncomputable def complexFibreOriginalSymmetricNestedNormSectionAlgHom :
    let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
    let OU := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U u
    let OV := complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ V v
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U u
    Γ(OV.toScheme, ⊤) →ₐ[ℂ] Γ(OU.toScheme, ⊤) :=
  affineSectionPullbackAlgHom
    (complexFibreOriginalSymmetricNormOpenToBase C σ U
      (complexFibreOriginalSymmetricRestrictedSection C σ hUV v))
    (complexFibreOriginalSymmetricNormOpenToBase C σ V v)
    (complexFibreOriginalSymmetricNestedNormSourceMap C σ hUV v)
    (complexFibreOriginalSymmetricNestedNormSourceMap_overBase C σ hUV v)
    ⊤ ⊤ (by simp)

/-- Exact ACTUAL local ℂ-algebra map intertwining both
restricted original scheme involutions on every section. -/
theorem complexFibreOriginalSymmetricNestedNormSectionAlgHom_swap
    (s : Γ((complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v).toScheme, ⊤)) :
    let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ V v
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U u
    complexFibreOriginalSymmetricNestedNormSectionAlgHom C σ hUV v
      (complexFibreOriginalSymmetricNormOpenAlgSwap C σ V v s) =
    complexFibreOriginalSymmetricNormOpenAlgSwap C σ U u
      (complexFibreOriginalSymmetricNestedNormSectionAlgHom C σ hUV v s) := by
  letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ V v
  letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U
    (complexFibreOriginalSymmetricRestrictedSection C σ hUV v)
  simpa only [complexFibreOriginalSymmetricNestedNormSectionAlgHom,
    affineSectionPullbackAlgHom_apply] using
      complexFibreOriginalSymmetricNestedNormSourceMap_sections_swap C σ hUV v s

/-- Under the exact ORIGINAL image-containment condition
the true original localized Γ-map is a ℂ-ALGEBRA EQUIVALENCE,
not simply a bijective point map: it is induced by r_n.appTop
and the proven original scheme isomorphism. -/
noncomputable def complexFibreOriginalSymmetricNestedNormSectionAlgEquiv
    (hContained :
      complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v ≤
        (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV).opensRange) :
    let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
    let OU := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U u
    let OV := complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ V v
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U u
    Γ(OV.toScheme, ⊤) ≃ₐ[ℂ] Γ(OU.toScheme, ⊤) := by
  let rO := complexFibreOriginalSymmetricNestedNormSourceMap C σ hUV v
  letI : IsIso rO :=
    complexFibreOriginalSymmetricNestedNormSourceMap_isIso C σ hUV v hContained
  let f := complexFibreOriginalSymmetricNestedNormSectionAlgHom C σ hUV v
  exact AlgEquiv.ofBijective f
    (by
      change Function.Bijective (rO.app ⊤).hom
      exact ConcreteCategory.bijective_of_isIso (rO.app ⊤))

/-- The actual localized FIXED REGULAR FUNCTIONS, with
the SAME original Γ(O_V), Γ(O_U) scheme involutions,
are isomorphic under the genuine image containment.
This is not yet the claimed t_n scheme isomorphism. -/
noncomputable def complexFibreOriginalSymmetricNestedNormFixedEquiv
    (hContained :
      complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v ≤
        (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV).opensRange) :
    let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ V v
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U u
    originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricNormOpenAlgSwap C σ V v) ≃ₐ[ℂ]
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricNormOpenAlgSwap C σ U u) := by
  letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ V v
  letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U
    (complexFibreOriginalSymmetricRestrictedSection C σ hUV v)
  exact originalInvolutiveFixedSubalgebra_equiv
    (complexFibreOriginalSymmetricNormOpenAlgSwap C σ V v)
    (complexFibreOriginalSymmetricNormOpenAlgSwap C σ U
      (complexFibreOriginalSymmetricRestrictedSection C σ hUV v))
    (complexFibreOriginalSymmetricNestedNormSectionAlgEquiv C σ hUV v hContained)
    (complexFibreOriginalSymmetricNestedNormSectionAlgHom_swap C σ hUV v)

end ArithCoh.Archimedean
