import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedFixedEquiv
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedNormNaturality

/-!
# Original invariant sheaf restriction is natural under TRUE nested pair charts

The invariant quotient chart Q_U is Spec S_U, where S_U is the
fixed subalgebra of the original ring Γ(B_U, O) for the actual
factor-exchange scheme automorphism τ_U.

For a norm-principal original open O_U ⊂ B_U the actual sheaf
restriction induces S_U → Γ(O_U, O)^(τ_U|O_U).
For nested original affine opens U⊆V and v∈Γ(B_V), we already
constructed the REAL diagram of source schemes

    O_U ----r_n----> O_V
     |                |
     v                v
    B_U ----r_UV----> B_V,

and proved r_n is equivariant for the restricted true swaps.

The first missing target-isomorphism comparison is the square
on the SAME original fixed ring coefficients:

  S_V  --ρ_UV--> S_U
   |              |
   v              v
  T_V  --ρ_n-->  T_U,   T_i = Γ(O_i)^(τ_i|O_i).

This module constructs all four maps as actual ℂ-algebra
homomorphisms, on the existing original affine sheaf carriers,
and proves the square by applying Γ(-,⊤) to the original
commuting SCHEME square and then restricting to the true
invariant SUBALGEBRAS.

This is stronger than equality of values on reduced complex
points; it retains nilpotents and the exact scheme restrictions.
It is not yet the full quotient target isomorphism. A next
step compares the localized S_V and S_U maps with this square
using pinned IsLocalization.ringHom_ext.

No Lean compilation, Lake, CI, or kernel claim: U source only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The true original invariant sheaf restriction from
S_U = Γ(B_U)^τ to T_U=Γ(D(Nτ(a)))^(τ|D(Nτ(a))),
constructed from the genuine original O.ι.appTop map. -/
noncomputable def complexFibreOriginalSymmetricNormFixedRestriction
    (U : (complexFibre C σ).affineOpens)
    (a : complexFibreOriginalSymmetricOrderedChartRing C σ U) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U a
    originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U) →ₐ[ℂ]
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricNormOpenAlgSwap C σ U a) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U a
  exact originalInvolutiveFixedSubalgebra_map
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    (complexFibreOriginalSymmetricNormOpenAlgSwap C σ U a)
    (complexFibreOriginalSymmetricNormOpenRestrictionAlgHom C σ U a)
    (complexFibreOriginalSymmetricNormOpenRestrictionAlgHom_swap C σ U a)

/-- The same original local restricted source scheme map
r_n:O_U→O_V induces an ACTUAL fixed algebra restriction
T_V→T_U on the real local sheaf coefficients, including
all nilpotent sections and not just their reduced classes. -/
noncomputable def complexFibreOriginalSymmetricNestedNormFixedRestriction
    {U V : (complexFibre C σ).affineOpens}
    (hUV : U.1 ≤ V.1)
    (v : complexFibreOriginalSymmetricOrderedChartRing C σ V) :
    let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ V v
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U u
    originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricNormOpenAlgSwap C σ V v) →ₐ[ℂ]
      originalInvolutiveFixedSubalgebra
        (complexFibreOriginalSymmetricNormOpenAlgSwap C σ U u) := by
  letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ V v
  letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U
    (complexFibreOriginalSymmetricRestrictedSection C σ hUV v)
  exact originalInvolutiveFixedSubalgebra_map
    (complexFibreOriginalSymmetricNormOpenAlgSwap C σ V v)
    (complexFibreOriginalSymmetricNormOpenAlgSwap C σ U
      (complexFibreOriginalSymmetricRestrictedSection C σ hUV v))
    (complexFibreOriginalSymmetricNestedNormSectionAlgHom C σ hUV v)
    (complexFibreOriginalSymmetricNestedNormSectionAlgHom_swap C σ hUV v)

/-- Exact commutativity of TRUE ORIGINAL invariant sheaf
restriction under the genuine nested norm-open square:
       localρ ∘ β_V = β_U ∘ ρ_UV.

In particular this proves the coefficient compatibility
needed to identify the future localized quotient map with
the existing localized Γ fixed-ring equivalence. -/
theorem complexFibreOriginalSymmetricNestedNormFixedRestriction_natural
    {U V : (complexFibre C σ).affineOpens}
    (hUV : U.1 ≤ V.1)
    (v : complexFibreOriginalSymmetricOrderedChartRing C σ V) :
    let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ V v
    letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U u
    (complexFibreOriginalSymmetricNestedNormFixedRestriction C σ hUV v).comp
      (complexFibreOriginalSymmetricNormFixedRestriction C σ V v) =
    (complexFibreOriginalSymmetricNormFixedRestriction C σ U u).comp
      (complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV) := by
  let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ V v
  letI := complexFibreOriginalSymmetricNormOpenAlgebra C σ U u
  let OV := complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v
  let OU := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U u
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let rO := complexFibreOriginalSymmetricNestedNormSourceMap C σ hUV v
  apply AlgHom.ext
  intro s
  apply Subtype.ext
  have h := congrArg
    (fun f :
      OU.toScheme ⟶ complexFibreOriginalSymmetricOrderedChart C σ V =>
      f.appTop.hom
        (s : complexFibreOriginalSymmetricOrderedChartRing C σ V))
    (originalSchemePullbackOpenMap_fac r OV OU
      (complexFibreOriginalSymmetricRestrictedNormOpen_preimage C σ hUV v))
  simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    complexFibreOriginalSymmetricNormFixedRestriction,
    complexFibreOriginalSymmetricNestedNormFixedRestriction,
    complexFibreOriginalSymmetricPairInvariantRestriction,
    originalInvolutiveFixedSubalgebra_map_apply,
    affineSectionPullbackAlgHom_apply] using h

end ArithCoh.Archimedean
