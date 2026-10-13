import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedQuotientOpenImage
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedTargetIso
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion

/-!
# The TRUE original nested symmetric-quotient chart transition IS an open immersion

For actual affine complex curve opens U⊆V, let
  B_U = U×_ℂU, B_V = V×_ℂV,
  Q_U = Spec Γ(B_U)^τU, Q_V = Spec Γ(B_V)^τV,
  t_UV : Q_U → Q_V.
The earlier source did NOT infer open immersion merely from being
a local isomorphism: local-isomorphism maps can be multi-sheeted.

The genuine preceding original-geometry producers now include:
* global injectivity of t_UV on ALL scheme points (iteration 49);
* for EVERY y∈Q_U, an actual invariant norm n=NτV(v)
  such that t_UV(y)∈D_QV(n), with D_BV(n) inside image(B_U);
* the ENTIRE inverse image t_UV⁻¹ D_QV(n) is the original norm-basic
  open of Q_U, and the restriction of t_UV to it is a SCHEME ISO
  onto the whole D_QV(n), conditional on precisely that image condition
  (iterations 45 and 48).

Thus every source point has the genuine open neighborhood i:W_U→Q_U
whose composite i≫t_UV is a scheme isomorphism followed by the TRUE
target open immersion D_QV(n).ι, hence an open immersion.

The PINNED Mathlib theorem IsOpenImmersion.of_forall_source_exists
combines these two EXACT properties—global injectivity and
source-local open immersions—to prove t_UV is an actual
IsOpenImmersion in the category of schemes.

This is the missing full target transition geometry, not global
Sym² gluing: mixed U,V overlap descent, separatedness, the
universal degree-two double divisor and metric/RR remain separate.

Uncompiled source-level U, no Lean/Lake/CI or kernel certification.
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

/-- The true original quotient transition is an OPEN IMMERSION:
the proof uses the strict original source point covering by
whole-preimage isomorphic norm-basic schemes AND global
injectivity, rather than misusing source-local isomorphism. -/
theorem complexFibreOriginalSymmetricQuotientTransition_isOpenImmersion :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    IsOpenImmersion (complexFibreOriginalSymmetricQuotientTransition C σ hUV) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let t := complexFibreOriginalSymmetricQuotientTransition C σ hUV
  apply IsOpenImmersion.of_forall_source_exists t
    (complexFibreOriginalSymmetricQuotientTransition_injective C σ hUV)
  intro y
  obtain ⟨v, hv, hmem⟩ :=
    complexFibreOriginalSymmetricNestedQuotientNorm_exists C σ hUV y
  let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
  let WU := complexFibreOriginalSymmetricQuotientNormBasicOpen C σ U u
  let WV := complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v
  let tₙ := complexFibreOriginalSymmetricNestedNormQuotientMap C σ hUV v
  have hy : y ∈ WU := by
    have h : y ∈ t ⁻¹ᵁ WV := hmem
    rw [complexFibreOriginalSymmetricQuotientRestrictedNormBasic_preimage
      C σ hUV v] at h
    exact h
  let i : WU.toScheme ⟶
      originalInvolutiveAffineQuotient
        (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ U) := WU.ι
  haveI hi : IsOpenImmersion i := inferInstance
  refine ⟨WU.toScheme, i, inferInstance, ?_, ?_⟩
  · exact (Scheme.Hom.mem_opensRange).mpr ⟨⟨y, hy⟩, rfl⟩
  · letI : IsIso tₙ :=
      complexFibreOriginalSymmetricNestedNormQuotientMap_isIso
        C σ hUV v hv
    have htₙ : IsOpenImmersion (tₙ ≫ WV.ι) := inferInstance
    have hFac : tₙ ≫ WV.ι = WU.ι ≫ t :=
      originalSchemePullbackOpenMap_fac t WV WU
        (complexFibreOriginalSymmetricQuotientRestrictedNormBasic_preimage
          C σ hUV v)
    change IsOpenImmersion (WU.ι ≫ t)
    rw [← hFac]
    exact htₙ

end ArithCoh.Archimedean
