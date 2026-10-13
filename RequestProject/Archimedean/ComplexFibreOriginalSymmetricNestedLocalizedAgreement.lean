import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedAwayMap
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricOriginalFixedLocalization
import Mathlib.RingTheory.Localization.Basic

/-!
# Agreement of original nested quotient localization with original fixed sheaf restriction

The first material remaining S2b-D2 proof after iteration 43 is to
identify two ring homomorphisms with the SAME source and target:

(1) the map on the actual localized invariant quotient chart
      ρ_n : S_V[1/n_V] → S_U[1/n_U]
    from the true original nested Γ(B_V)^τV → Γ(B_U)^τU;

(2) the map obtained from the real localized source sheaf square,
    transported through the already built original canonical
    equivariant localization isomorphisms
      e_V : S_V[1/n_V] ≃ Γ(D_BV(n_V))^τV,
      e_U : S_U[1/n_U] ≃ Γ(D_BU(n_U))^τU:

      e_U⁻¹ ∘ (r_n)^*|fixed ∘ e_V.

Iteration 42 supplies the exact original unlocalized coefficient
square, and iteration 43 supplies the precise image of every
original invariant coefficient under ρ_n. Both maps above are
ring homomorphisms from the same original localized coefficient
ring; pinned IsLocalization.ringHom_ext upgrades the equality
on S_V to the equality on ALL of S_V[1/n_V].

Consequently, under the original source-image containment from
iteration 39, the restriction of the ORIGINAL quotient coefficient
ring becomes bijective, as it is conjugate to the genuine
source-fixed Γ isomorphism from iteration 41.

This is not yet a kernel-checked proof or the *scheme*-level
isomorphism of the target norm-open transition; the latter must
be identified using the pinned basicOpenIsoSpecAway and a
locally restricted Spec-map naturality square.

NO Lean/Lake/CI; source candidate U only.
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

/-- The ACTUAL original localized fixed-sheaf restriction,
conjugated by both previously constructed ORIGINAL
fixed-localization isomorphisms. It has precisely the
same type as the actual invariant quotient localization
map ρ_UV,n, and is built from the SAME source schemes. -/
noncomputable def complexFibreOriginalSymmetricNestedNormFixedSheafTransport :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let SV := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)
    let SU := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    let nV : SV := complexFibreOriginalSymmetricChartOrbitNorm C σ V v
    let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
    let nU : SU := complexFibreOriginalSymmetricChartOrbitNorm C σ U u
    Localization.Away nV →+* Localization.Away nU := by
  let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
  let AV := complexFibreOriginalSymmetricOrderedChartRing C σ V
  let AU := complexFibreOriginalSymmetricOrderedChartRing C σ U
  let OV := complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v
  let OU := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U u
  let LV := Γ(OV.toScheme, ⊤)
  let LU := Γ(OU.toScheme, ⊤)
  letI : Algebra ℂ AV := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI : Algebra ℂ AU := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI : Algebra ℂ LV := complexFibreOriginalSymmetricNormOpenAlgebra C σ V v
  letI : Algebra ℂ LU := complexFibreOriginalSymmetricNormOpenAlgebra C σ U u
  letI : Algebra AV LV := OV.ι.appTop.hom.toAlgebra
  letI : Algebra AU LU := OU.ι.appTop.hom.toAlgebra
  letI : IsScalarTower ℂ AV LV :=
    complexFibreOriginalSymmetricNormOpen_isScalarTower C σ V v
  letI : IsScalarTower ℂ AU LU :=
    complexFibreOriginalSymmetricNormOpen_isScalarTower C σ U u
  let τAV := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V
  let τAU := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
  let τLV := complexFibreOriginalSymmetricNormOpenAlgSwap C σ V v
  let τLU := complexFibreOriginalSymmetricNormOpenAlgSwap C σ U u
  let SV := originalInvolutiveFixedSubalgebra τAV
  let SU := originalInvolutiveFixedSubalgebra τAU
  let TV := originalInvolutiveFixedSubalgebra τLV
  let TU := originalInvolutiveFixedSubalgebra τLU
  letI : Algebra SV TV :=
    (originalInvolutiveFixedAlgebraMap τAV τLV
      (complexFibreOriginalSymmetricNormOpen_isScalarTower_swap C σ V v)).toRingHom.toAlgebra
  letI : Algebra SU TU :=
    (originalInvolutiveFixedAlgebraMap τAU τLU
      (complexFibreOriginalSymmetricNormOpen_isScalarTower_swap C σ U u)).toRingHom.toAlgebra
  let eV := complexFibreOriginalSymmetricNormOpen_fixedLocalizationEquiv C σ V v
  let eU := complexFibreOriginalSymmetricNormOpen_fixedLocalizationEquiv C σ U u
  let m : TV →+* TU :=
    (complexFibreOriginalSymmetricNestedNormFixedRestriction C σ hUV v).toRingHom
  exact eU.symm.toRingHom.comp (m.comp eV.toRingHom)

/-- The SAME actual original nested invariant quotient map on
localized rings equals the actual original source Γ-fixed
restriction map, transported by both canonical original
fixed-localization equivalences.

Equality is on ALL localized elements, via pinned
IsLocalization.ringHom_ext, not merely on the chosen norms
or selected complex-rational points. -/
theorem complexFibreOriginalSymmetricNestedNormAwayMap_agrees_fixedSheaf :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricNestedNormAwayMap C σ hUV v =
      complexFibreOriginalSymmetricNestedNormFixedSheafTransport C σ hUV v := by
  let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
  let AV := complexFibreOriginalSymmetricOrderedChartRing C σ V
  let AU := complexFibreOriginalSymmetricOrderedChartRing C σ U
  let OV := complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v
  let OU := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U u
  let LV := Γ(OV.toScheme, ⊤)
  let LU := Γ(OU.toScheme, ⊤)
  letI : Algebra ℂ AV := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI : Algebra ℂ AU := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI : Algebra ℂ LV := complexFibreOriginalSymmetricNormOpenAlgebra C σ V v
  letI : Algebra ℂ LU := complexFibreOriginalSymmetricNormOpenAlgebra C σ U u
  letI : Algebra AV LV := OV.ι.appTop.hom.toAlgebra
  letI : Algebra AU LU := OU.ι.appTop.hom.toAlgebra
  letI : IsScalarTower ℂ AV LV :=
    complexFibreOriginalSymmetricNormOpen_isScalarTower C σ V v
  letI : IsScalarTower ℂ AU LU :=
    complexFibreOriginalSymmetricNormOpen_isScalarTower C σ U u
  let τAV := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V
  let τAU := complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U
  let τLV := complexFibreOriginalSymmetricNormOpenAlgSwap C σ V v
  let τLU := complexFibreOriginalSymmetricNormOpenAlgSwap C σ U u
  let SV := originalInvolutiveFixedSubalgebra τAV
  let SU := originalInvolutiveFixedSubalgebra τAU
  let TV := originalInvolutiveFixedSubalgebra τLV
  let TU := originalInvolutiveFixedSubalgebra τLU
  letI : Algebra SV TV :=
    (originalInvolutiveFixedAlgebraMap τAV τLV
      (complexFibreOriginalSymmetricNormOpen_isScalarTower_swap C σ V v)).toRingHom.toAlgebra
  letI : Algebra SU TU :=
    (originalInvolutiveFixedAlgebraMap τAU τLU
      (complexFibreOriginalSymmetricNormOpen_isScalarTower_swap C σ U u)).toRingHom.toAlgebra
  let eV := complexFibreOriginalSymmetricNormOpen_fixedLocalizationEquiv C σ V v
  let eU := complexFibreOriginalSymmetricNormOpen_fixedLocalizationEquiv C σ U u
  let ρ : SV →+* SU :=
    (complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV).toRingHom
  let m : TV →+* TU :=
    (complexFibreOriginalSymmetricNestedNormFixedRestriction C σ hUV v).toRingHom
  let nV : SV := complexFibreOriginalSymmetricChartOrbitNorm C σ V v
  let nU : SU := complexFibreOriginalSymmetricChartOrbitNorm C σ U u
  apply IsLocalization.ringHom_ext (Submonoid.powers nV)
  apply RingHom.ext
  intro s
  have hρ :=
    complexFibreOriginalSymmetricNestedNormAwayMap_coefficients C σ hUV v s
  have hβ := congrArg (fun f : SV →ₐ[ℂ] TU => f s)
    (complexFibreOriginalSymmetricNestedNormFixedRestriction_natural C σ hUV v)
  apply eU.injective
  change
    eU (complexFibreOriginalSymmetricNestedNormAwayMap C σ hUV v
      (algebraMap SV (Localization.Away nV) s)) =
    m (eV (algebraMap SV (Localization.Away nV) s))
  rw [hρ, eU.commutes, eV.commutes]
  exact hβ.symm

/-- In the presence of the EXACT image-containment hypothesis
from the original scheme, the actual original quotient norm
localization map is BIJECTIVE, since it is conjugate to the
genuine original source-fixed sheaf Γ equivalence.

This is an algebraic isomorphism statement on the SAME original
localized invariant coefficient rings, not yet an independent
proof of a scheme-level target transition isomorphism. -/
theorem complexFibreOriginalSymmetricNestedNormAwayMap_bijective
    (hContained :
      complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v ≤
        (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV).opensRange) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    Function.Bijective (complexFibreOriginalSymmetricNestedNormAwayMap
      C σ hUV v) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  rw [complexFibreOriginalSymmetricNestedNormAwayMap_agrees_fixedSheaf]
  let e :=
    complexFibreOriginalSymmetricNestedNormFixedEquiv C σ hUV v hContained
  -- Both outer arrows are canonical original fixed-localization equivalences
  -- and the middle arrow is the actual source-fixed algebra equivalence e.
  exact Function.Bijective.comp
    (complexFibreOriginalSymmetricNormOpen_fixedLocalizationEquiv C σ U
      (complexFibreOriginalSymmetricRestrictedSection C σ hUV v)).symm.bijective
    (Function.Bijective.comp e.bijective
      (complexFibreOriginalSymmetricNormOpen_fixedLocalizationEquiv C σ V v).bijective)

end ArithCoh.Archimedean
