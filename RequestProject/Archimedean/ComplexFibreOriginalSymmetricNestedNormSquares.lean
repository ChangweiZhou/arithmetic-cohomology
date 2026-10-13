import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedNormNaturality
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientBasicPullback
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Nested original quotient transitions commute on the SAME norm basic opens

For true affine original curve opens U⊆V, let r_UV:B_U→B_V
be the ACTUAL open immersion of ordered-pair schemes, t_UV:Q_U→Q_V
the corresponding finite-invariant-quotient target morphism,
and q_U:B_U→Q_U, q_V:B_V→Q_V the original quotient chart maps.
The global original square r_UV≫q_V=q_U≫t_UV was proved before.

For any TRUE original regular function v on B_V, let
v_U=r_UV^*(v), n_V=NτV(v), n_U=NτU(v_U).
Iteration 37 proves that the genuine source and quotient target
preimages of the norm-principal opens match exactly.

This module turns those literal original open equalities into
ACTUAL restricted scheme morphisms
  r_n : D_BU(n_U) → D_BV(n_V)
  t_n : D_QU(n_U) → D_QV(n_V)
using the pinned open-immersion lift. It proves r_n is
an open immersion because r_UV is an original open immersion.
Finally it proves the restricted *quotient square*
   r_n≫q_V|D(n_V) = q_U|D(n_U)≫t_n
as scheme morphisms, by cancelling the TRUE target
open immersion D_QV(n_V).ι.

This is the exact compatibility input needed before comparing
the target transition t_n with a canonical localization map
and proving it becomes a local isomorphism on the original
nested-source image. This source does NOT assert target
openness nor effective global Sym² gluing.

Uncompiled source candidate U, no Lean/Lake/CI.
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

/-- The true SOURCE restriction of the ORIGINAL nested
ordered-pair open immersion to the corresponding actual
norm-principal affine opens. -/
def complexFibreOriginalSymmetricNestedNormSourceMap :
    (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
      (complexFibreOriginalSymmetricRestrictedSection C σ hUV v)).toScheme ⟶
    (complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v).toScheme :=
  originalSchemePullbackOpenMap
    (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV)
    (complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v)
    (complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
      (complexFibreOriginalSymmetricRestrictedSection C σ hUV v))
    (complexFibreOriginalSymmetricRestrictedNormOpen_preimage C σ hUV v)

/-- The true QUOTIENT TARGET transition on the corresponding
actual norm basic opens, induced from the already constructed
Spec invariant ring map t_UV. -/
def complexFibreOriginalSymmetricNestedNormQuotientMap :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    (complexFibreOriginalSymmetricQuotientNormBasicOpen C σ U
      (complexFibreOriginalSymmetricRestrictedSection C σ hUV v)).toScheme ⟶
    (complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v).toScheme := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  exact originalSchemePullbackOpenMap
    (complexFibreOriginalSymmetricQuotientTransition C σ hUV)
    (complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v)
    (complexFibreOriginalSymmetricQuotientNormBasicOpen C σ U
      (complexFibreOriginalSymmetricRestrictedSection C σ hUV v))
    (complexFibreOriginalSymmetricQuotientRestrictedNormBasic_preimage
      C σ hUV v)

/-- The restricted ACTUAL source map stays an open immersion:
compose it with the true target basic-open immersion, use
the preceding exact open lifting square and the previous
IsOpenImmersion of the original full r_UV. -/
theorem complexFibreOriginalSymmetricNestedNormSourceMap_isOpenImmersion :
    IsOpenImmersion (complexFibreOriginalSymmetricNestedNormSourceMap
      C σ hUV v) := by
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let OU := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U
    (complexFibreOriginalSymmetricRestrictedSection C σ hUV v)
  let OV := complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v
  letI : IsOpenImmersion r :=
    complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion C σ hUV
  haveI : IsOpenImmersion
      (complexFibreOriginalSymmetricNestedNormSourceMap C σ hUV v ≫ OV.ι) := by
    rw [originalSchemePullbackOpenMap_fac]
    infer_instance
  exact IsOpenImmersion.of_comp _ OV.ι

/-- The localized original quotient maps and BOTH genuine
nested source/target norm restrictions form a COMMUTING
SQUARE of original schemes, not just an equality on
complex-rational or reduced points. -/
theorem complexFibreOriginalSymmetricNestedNorm_quotientSquare :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    complexFibreOriginalSymmetricNestedNormSourceMap C σ hUV v ≫
      complexFibreOriginalSymmetricRestrictedQuotientNormMap C σ V v =
    complexFibreOriginalSymmetricRestrictedQuotientNormMap C σ U
      (complexFibreOriginalSymmetricRestrictedSection C σ hUV v) ≫
      complexFibreOriginalSymmetricNestedNormQuotientMap C σ hUV v := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let t := complexFibreOriginalSymmetricQuotientTransition C σ hUV
  let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
  let OU := complexFibreOriginalSymmetricChartOrbitNormOpen C σ U u
  let OV := complexFibreOriginalSymmetricChartOrbitNormOpen C σ V v
  let QU := complexFibreOriginalSymmetricQuotientNormBasicOpen C σ U u
  let QV := complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v
  let qU := complexFibreOriginalSymmetricPairQuotientChart C σ U
  let qV := complexFibreOriginalSymmetricPairQuotientChart C σ V
  let rO := complexFibreOriginalSymmetricNestedNormSourceMap C σ hUV v
  let tQ := complexFibreOriginalSymmetricNestedNormQuotientMap C σ hUV v
  let qUO := complexFibreOriginalSymmetricRestrictedQuotientNormMap C σ U u
  let qVO := complexFibreOriginalSymmetricRestrictedQuotientNormMap C σ V v
  apply (cancel_mono QV.ι).1
  calc
    (rO ≫ qVO) ≫ QV.ι = rO ≫ (OV.ι ≫ qV) := by
      rw [Category.assoc,
        complexFibreOriginalSymmetricRestrictedQuotientNormMap_fac]
    _ = (OU.ι ≫ r) ≫ qV := by
      rw [← Category.assoc, originalSchemePullbackOpenMap_fac]
    _ = OU.ι ≫ (r ≫ qV) := by rw [Category.assoc]
    _ = OU.ι ≫ (qU ≫ t) := by
      rw [complexFibreOriginalSymmetricQuotientTransition_square C σ hUV]
    _ = (OU.ι ≫ qU) ≫ t := by rw [Category.assoc]
    _ = (qUO ≫ QU.ι) ≫ t := by
      rw [complexFibreOriginalSymmetricRestrictedQuotientNormMap_fac]
    _ = qUO ≫ (QU.ι ≫ t) := by rw [Category.assoc]
    _ = qUO ≫ (tQ ≫ QV.ι) := by
      rw [originalSchemePullbackOpenMap_fac]
    _ = (qUO ≫ tQ) ≫ QV.ι := by rw [Category.assoc]

end ArithCoh.Archimedean
