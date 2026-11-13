import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientBasicPullback
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# TRUE quotient-principal open equals Spec of the same fixed-ring localization

Let B_U=U×_C U be the original affine product chart, let A_U
be its genuine global regular-function ring, let τ be its
original scheme factor swap and S=A_U^τ its actual invariant
subalgebra. For n=a τ(a)∈S, iteration 31 constructed the
cartesian original scheme square

  O=D_B(n)  →  B_U
     ↓           ↓ q_U
  Q_n=D_S(n) → Spec S.

The pinned Mathlib module `AlgebraicGeometry.Restrict` already has
the exact *scheme* isomorphism

  basicOpenIsoSpecAway (n:S) :
      D_S(n).toScheme ≅ Spec (Localization.Away n)

together with its normalization as a scheme morphism OVER Spec S:
its composite with `Spec.map (algebraMap S (Localization.Away n))`
is the original basic-open immersion.

This module INSTantiates that existing genuine-isomorphism on the
actual original S=A_U^τ and constructs the resulting actual map
  D_B(n).toScheme → Spec (Localization.Away (n:S)).
It proves its composition with the actual localized quotient
structure morphism agrees with the ORIGINAL `q_U` restricted
along the real source open immersion.

No synthetic model or assumption that U≈A¹. These are
U source candidates; no Lean/Lake/CI, and the overlap/gluing
of DIFFERENT original U,V is not asserted.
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

/-- The actual target basic open `D_S(n)` of the
original local quotient q_U is canonically Spec S[1/n].
The iso is the pinned Mathlib `basicOpenIsoSpecAway`
for the EXACT original invariant ring, not a chosen map. -/
noncomputable def complexFibreOriginalSymmetricQuotientNormBasicOpenIsoAway :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let S := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
    (complexFibreOriginalSymmetricQuotientNormBasicOpen C σ U a).toScheme ≅
      Spec (CommRingCat.of (Localization.Away n)) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let S := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
  exact basicOpenIsoSpecAway n

/-- The precise normalization of the ACTUAL original target
iso: the composite `Spec S[1/n]→Spec S` is the true
open immersion of the same D_S(n), on all scheme points. -/
theorem complexFibreOriginalSymmetricQuotientNormBasicOpenIsoAway_fac :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let S := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
    (complexFibreOriginalSymmetricQuotientNormBasicOpenIsoAway C σ U a).hom ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap S (Localization.Away n))) =
      (complexFibreOriginalSymmetricQuotientNormBasicOpen C σ U a).ι := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let S := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
  change (basicOpenIsoSpecAway n).hom ≫
    Spec.map (CommRingCat.ofHom (algebraMap S (Localization.Away n))) =
      (PrimeSpectrum.basicOpen n).ι
  exact IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- The actual source norm-open of the original curve product
maps into the correctly normalized Spec of the original
invariant-ring localization, via the TRUE restricted quotient. -/
def complexFibreOriginalSymmetricNormOpenToQuotientAway :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let S := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
    (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).toScheme ⟶
      Spec (CommRingCat.of (Localization.Away n)) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact complexFibreOriginalSymmetricRestrictedQuotientNormMap C σ U a ≫
    (complexFibreOriginalSymmetricQuotientNormBasicOpenIsoAway C σ U a).hom

/-- This localized source map returns to exactly the ORIGINAL
finite quotient q_U, via the ACTUAL inclusion of the
original source norm-principal subscheme. No analytic or
set-theoretic identification is used. -/
theorem complexFibreOriginalSymmetricNormOpenToQuotientAway_fac :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    let S := originalInvolutiveFixedSubalgebra
      (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
    let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
    complexFibreOriginalSymmetricNormOpenToQuotientAway C σ U a ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap S (Localization.Away n))) =
      (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U a).ι ≫
        complexFibreOriginalSymmetricPairQuotientChart C σ U := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let S := originalInvolutiveFixedSubalgebra
    (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U)
  let n : S := complexFibreOriginalSymmetricChartOrbitNorm C σ U a
  change
    (complexFibreOriginalSymmetricRestrictedQuotientNormMap C σ U a ≫
      (complexFibreOriginalSymmetricQuotientNormBasicOpenIsoAway C σ U a).hom) ≫
      Spec.map (CommRingCat.ofHom
        (algebraMap S (Localization.Away n))) = _
  rw [Category.assoc,
    complexFibreOriginalSymmetricQuotientNormBasicOpenIsoAway_fac,
    complexFibreOriginalSymmetricRestrictedQuotientNormMap_fac]

end ArithCoh.Archimedean
