import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedNormSourceIso
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricRestrictedSwap

/-!
# Exact swap equivariance of the ORIGINAL restricted nested norm-open schemes

Let U⊆V be original complex-curve affine opens, r:B_U→B_V
the actual original product open immersion and τ_U,τ_V the
actual factor exchanges. For a true section v∈Γ(B_V,O), put
v_U=r* v. The source of the restricted norm map is
O_U=D_{B_U}(Nτ_U(v_U)), while its target is
O_V=D_{B_V}(Nτ_V(v)). Both opens were shown to be stable
under their respective TRUE original scheme swaps.

This file proves, for the SAME original r_n:O_U→O_V from
iteration 38 and the SAME actual restricted original swaps
τ_{U,n},τ_{V,n} from iteration 28, the entire scheme identity

    r_n ≫ τ_{V,n} = τ_{U,n} ≫ r_n.

The proof cancels the real target open immersion O_V.ι and
uses the previously proved global original restriction
equivariance r≫τ_V=τ_U≫r. It then applies actual
Γ(-,⊤) contravariance to obtain

    res_n ∘ τ_V^* = τ_U^* ∘ res_n

on ALL regular sections, not merely selected function values.
In particular, the action is compatible with the real
nonreduced original scheme structure.

This is the source-level equivariance input for transporting
a genuine original local sheaf isomorphism to fixed rings.
It does NOT assert an invariant quotient target isomorphism.

No Lean/Lake/CI; unvalidated source candidate U.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  {U V : (complexFibre C σ).affineOpens}
  (hUV : U.1 ≤ V.1)
  (v : complexFibreOriginalSymmetricOrderedChartRing C σ V)

/-- Literal scheme-level equivariance of the *actual restricted*
original nested source map and restricted original factor swaps. -/
theorem complexFibreOriginalSymmetricNestedNormSourceMap_swap :
    complexFibreOriginalSymmetricNestedNormSourceMap C σ hUV v ≫
      complexFibreOriginalSymmetricNormOpenSchemeSwap C σ V v =
    complexFibreOriginalSymmetricNormOpenSchemeSwap C σ U
        (complexFibreOriginalSymmetricRestrictedSection C σ hUV v) ≫
      complexFibreOriginalSymmetricNestedNormSourceMap C σ hUV v := by
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let τU := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  let τV := complexFibreOriginalSymmetricOrderedChartSwap C σ V
  let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
  let OU := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U u
  let OV := complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v
  let rO := complexFibreOriginalSymmetricNestedNormSourceMap C σ hUV v
  let τUO := complexFibreOriginalSymmetricNormOpenSchemeSwap C σ U u
  let τVO := complexFibreOriginalSymmetricNormOpenSchemeSwap C σ V v
  apply (cancel_mono OV.ι).1
  calc
    (rO ≫ τVO) ≫ OV.ι = rO ≫ (OV.ι ≫ τV) := by
      rw [Category.assoc, originalSchemeStableOpenSwap_fac]
    _ = (OU.ι ≫ r) ≫ τV := by
      rw [← Category.assoc, originalSchemePullbackOpenMap_fac]
    _ = OU.ι ≫ (r ≫ τV) := by rw [Category.assoc]
    _ = OU.ι ≫ (τU ≫ r) := by
      rw [complexFibreOriginalSymmetricOrderedChartRestrict_swap C σ hUV]
    _ = (OU.ι ≫ τU) ≫ r := by rw [Category.assoc]
    _ = (τUO ≫ OU.ι) ≫ r := by
      rw [originalSchemeStableOpenSwap_fac]
    _ = τUO ≫ (OU.ι ≫ r) := by rw [Category.assoc]
    _ = τUO ≫ (rO ≫ OV.ι) := by
      rw [originalSchemePullbackOpenMap_fac]
    _ = (τUO ≫ rO) ≫ OV.ι := by rw [Category.assoc]

/-- The original restricted Γ-map is equivariant for the
original local regular-function involutions, as a literal
CommRingCat equation. This retains all nilpotent coefficients. -/
theorem complexFibreOriginalSymmetricNestedNormSourceMap_sections_swap
    (s : Γ((complexFibreOriginalSymmetricChartOrbitNormOpen
      C σ V v).toScheme, ⊤)) :
    (complexFibreOriginalSymmetricNestedNormSourceMap
      C σ hUV v).appTop.hom
        ((complexFibreOriginalSymmetricNormOpenSchemeSwap
          C σ V v).appTop.hom s) =
      (complexFibreOriginalSymmetricNormOpenSchemeSwap C σ U
          (complexFibreOriginalSymmetricRestrictedSection C σ hUV v)).appTop.hom
        ((complexFibreOriginalSymmetricNestedNormSourceMap
          C σ hUV v).appTop.hom s) := by
  have h := congrArg
    (fun f :
      (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
        (complexFibreOriginalSymmetricRestrictedSection C σ hUV v)).toScheme ⟶
      (complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v).toScheme =>
      f.appTop.hom s)
    (complexFibreOriginalSymmetricNestedNormSourceMap_swap C σ hUV v)
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using h

end ArithCoh.Archimedean
