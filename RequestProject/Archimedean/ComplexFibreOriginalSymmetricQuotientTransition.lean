import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNormalizedLocalizationAgreement
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairInvariantCocycle
import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Real original quotient transition for nested affine-curve charts

Let U⊆V be ACTUAL original affine opens of the original
complex curve X_C, and let B_U=U×_C U, B_V=V×_C V.
We already constructed the ACTUAL original open immersion
r_UV:B_U→B_V, with its genuine equivariance for both original
scheme swaps. Its section map induces a true invariant
algebra homomorphism ρ_UV:S_V→S_U, S_U=Γ(B_U)^τ_U.

The first missing ORIGINAL quotient overlap producer is
not the algebra map ρ_UV in isolation: it is the actual
SCHEME morphism t_UV:Q_U=Spec S_U→Q_V=Spec S_V and the
exact square

      B_U  --r_UV--> B_V
       |              |
      q_U            q_V
       |              |
       v              v
      Q_U  --t_UV--> Q_V

with q_U and q_V the previously constructed finite
original quotient chart morphisms.

We construct t_UV from the exact ring restriction ρ_UV
with Spec.map, identify ρ_UV followed by the literal fixed
subalgebra inclusion with the original r_UV.appTop, and
use Scheme.isoSpec_hom_naturality for the true original
scheme B_U/B_V. This proves the commutative square as
a full scheme-morphism equality. It does not assert that
t_UV is an open immersion; that is the remaining
mathematical quotient-overlap localization/descent gate.

Only source U; no Lean/Lake/CI.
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

/-- ACTUAL original quotient chart transition Q_U→Q_V
dual to the true invariant regular-function restriction
Γ(B_V)^τ_V→Γ(B_U)^τ_U. -/
def complexFibreOriginalSymmetricQuotientTransition :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    originalInvolutiveAffineQuotient
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U) ⟶
      originalInvolutiveAffineQuotient
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact Spec.map (CommRingCat.ofHom
    (complexFibreOriginalSymmetricPairInvariantRestriction
      C σ hUV).toRingHom)

/-- The TRUE original quotient transition on coordinate rings
commutes with actual inclusions into the original B_U regular
functions. This is the precise ring-map input for the original
scheme comparison, not equality of two chosen presentations. -/
theorem complexFibreOriginalSymmetricQuotientTransition_coefficients :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let SV := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)
    let SU := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    (CommRingCat.ofHom
        (complexFibreOriginalSymmetricPairInvariantRestriction
          C σ hUV).toRingHom) ≫
      CommRingCat.ofHom (Subalgebra.val SU).toRingHom =
    (CommRingCat.ofHom (Subalgebra.val SV).toRingHom) ≫
      (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV).appTop := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let SV := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)
  let SU := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  change
    ((complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV s : SU) :
       complexFibreOriginalSymmetricOrderedChartRing C σ U) =
    (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV).appTop.hom
      (s : complexFibreOriginalSymmetricOrderedChartRing C σ V)
  exact originalInvolutiveFixedSubalgebra_map_apply
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    (complexFibreOriginalSymmetricOrderedChartRestrictAlgHom C σ hUV)
    (complexFibreOriginalSymmetricOrderedChartRestrictAlgHom_swap C σ hUV) s

/-- Source-level original quotient square for TRUE nested opens:
r_UV≫q_V = q_U≫t_UV AS MORPHISMS OF SCHEMES,
not only on complex points or in K₀.

The proof uses the ring compatibility and the pinned
natural affine-spectrum comparison for the actual B_U. -/
theorem complexFibreOriginalSymmetricQuotientTransition_square :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV ≫
      complexFibreOriginalSymmetricPairQuotientChart C σ V =
    complexFibreOriginalSymmetricPairQuotientChart C σ U ≫
      complexFibreOriginalSymmetricQuotientTransition C σ hUV := by
  let BU := complexFibreOriginalSymmetricOrderedChart C σ U
  let BV := complexFibreOriginalSymmetricOrderedChart C σ V
  letI : IsAffine BU :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ U
  letI : IsAffine BV :=
    complexFibreOriginalSymmetricOrderedChart_isAffine C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let SV := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V)
  let SU := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let f := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let incV : CommRingCat.of SV ⟶
      CommRingCat.of (complexFibreOriginalSymmetricOrderedChartRing C σ V) :=
    CommRingCat.ofHom (Subalgebra.val SV).toRingHom
  let incU : CommRingCat.of SU ⟶
      CommRingCat.of (complexFibreOriginalSymmetricOrderedChartRing C σ U) :=
    CommRingCat.ofHom (Subalgebra.val SU).toRingHom
  let t : CommRingCat.of SV ⟶ CommRingCat.of SU :=
    CommRingCat.ofHom
      (complexFibreOriginalSymmetricPairInvariantRestriction C σ hUV).toRingHom
  change f ≫ (BV.isoSpec.hom ≫ Spec.map incV) =
    (BU.isoSpec.hom ≫ Spec.map incU) ≫ Spec.map t
  calc
    f ≫ (BV.isoSpec.hom ≫ Spec.map incV) =
      (BU.isoSpec.hom ≫ Spec.map f.appTop) ≫ Spec.map incV := by
        rw [← Category.assoc, ← Scheme.isoSpec_hom_naturality f]
    _ = BU.isoSpec.hom ≫ Spec.map (incV ≫ f.appTop) := by
      rw [Category.assoc, Spec.map_comp]
    _ = BU.isoSpec.hom ≫ Spec.map (t ≫ incU) := by
      rw [complexFibreOriginalSymmetricQuotientTransition_coefficients C σ hUV]
    _ = (BU.isoSpec.hom ≫ Spec.map incU) ≫ Spec.map t := by
      rw [Category.assoc, Spec.map_comp]

/-- A strict original triple transition is already implied by
the previously constructed invariant restriction cocycle.
It remains a true scheme equality and does not falsely
assert that the transition is an open immersion. -/
theorem complexFibreOriginalSymmetricQuotientTransition_comp
    {W : (complexFibre C σ).affineOpens}
    (hVW : V.1 ≤ W.1) :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ W
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricQuotientTransition C σ hUV ≫
      complexFibreOriginalSymmetricQuotientTransition C σ hVW =
    complexFibreOriginalSymmetricQuotientTransition C σ (hUV.trans hVW) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ W
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  simp only [complexFibreOriginalSymmetricQuotientTransition]
  rw [← Spec.map_comp]
  congr 1
  exact congrArg (fun f => CommRingCat.ofHom f.toRingHom)
    (complexFibreOriginalSymmetricPairInvariantRestriction_comp
      C σ hUV hVW).symm

end ArithCoh.Archimedean
