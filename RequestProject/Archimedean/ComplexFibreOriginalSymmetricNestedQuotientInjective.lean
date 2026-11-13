import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedQuotientNormCover
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricNestedTargetIso
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# Original quotient nested transition is GLOBALLY injective on scheme points

The earlier local-isomorphism theorem for original quotient
t_UV:Q_U→Q_V is unusually strong: for a true original
v∈Γ(B_V) with D_BV(Nτ(v)) contained in the original nested
source open image, the ENTIRE preimage of the corresponding
target open D_QV(Nτ(v)) maps isomorphically onto that target
open. This is much stronger than an abstract source-local
isomorphism, which need not imply global injectivity.

Iteration 48 proves those full-preimage domains cover ALL Q_U.
This module combines the exact two facts and proves:
   Function.Injective (t_UV : Q_U → Q_V)
for ALL original underlying scheme points.

If t_UV(y₁)=t_UV(y₂), choose an original norm witness v
for y₁ from the actual quotient cover. The equal image
puts y₂ in the SAME full preimage of D_QV(Nτ(v)).
The SAME pinned original restricted target morphism t_n
is an isomorphism on that entire preimage (iteration 45);
therefore the two points coincide. This rules out the
multi-sheeted-cover obstruction and does NOT misuse
source-locality of open immersion.

The remaining open-immersion gate is the GLOBAL topology
and stalk comparison, or a correct target-local criterion
using these full-preimage isomorphisms. This source does
not mark t_UV an open immersion yet.

No Lean/Lake/CI; U source candidate, not certified.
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

/-- The ACTUAL original quotient transition t_UV is
injective on all underlying scheme points: the true
norm-principal FULL-preimage isomorphisms cover its source.

This is a global property that does not follow from
local isomorphism on unrelated source opens. -/
theorem complexFibreOriginalSymmetricQuotientTransition_injective :
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
    letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
    Function.Injective (complexFibreOriginalSymmetricQuotientTransition C σ hUV) := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ V
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let t := complexFibreOriginalSymmetricQuotientTransition C σ hUV
  intro y₁ y₂ hEq
  obtain ⟨v, hvContain, hmem⟩ :=
    complexFibreOriginalSymmetricNestedQuotientNorm_exists C σ hUV y₁
  let u := complexFibreOriginalSymmetricRestrictedSection C σ hUV v
  let WU := complexFibreOriginalSymmetricQuotientNormBasicOpen C σ U u
  let WV := complexFibreOriginalSymmetricQuotientNormBasicOpen C σ V v
  let tₙ := complexFibreOriginalSymmetricNestedNormQuotientMap C σ hUV v
  have hWU₁ : y₁ ∈ WU := by
    have h : y₁ ∈ t ⁻¹ᵁ WV := hmem
    rw [complexFibreOriginalSymmetricQuotientRestrictedNormBasic_preimage
      C σ hUV v] at h
    exact h
  have hWU₂ : y₂ ∈ WU := by
    have h : y₂ ∈ t ⁻¹ᵁ WV := by
      change t y₂ ∈ WV
      rw [← hEq]
      exact hmem
    rw [complexFibreOriginalSymmetricQuotientRestrictedNormBasic_preimage
      C σ hUV v] at h
    exact h
  let p : WU.toScheme := ⟨y₁, hWU₁⟩
  let q : WU.toScheme := ⟨y₂, hWU₂⟩
  have hFac : tₙ ≫ WV.ι = WU.ι ≫ t :=
    originalSchemePullbackOpenMap_fac t WV WU
      (complexFibreOriginalSymmetricQuotientRestrictedNormBasic_preimage
        C σ hUV v)
  have hRestricted : tₙ p = tₙ q := by
    apply WV.ι.isOpenEmbedding.injective
    calc
      WV.ι (tₙ p) = t y₁ := by
        have h := congrArg
          (fun f : WU.toScheme ⟶
            originalInvolutiveAffineQuotient
              (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V) =>
              f p) hFac
        simpa only [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply] using h
      _ = t y₂ := hEq
      _ = WV.ι (tₙ q) := by
        have h := congrArg
          (fun f : WU.toScheme ⟶
            originalInvolutiveAffineQuotient
              (complexFibreOriginalSymmetricOrderedChartAlgSwap C σ V) =>
              f q) hFac
        simpa only [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply] using h.symm
  haveI : IsIso tₙ :=
    complexFibreOriginalSymmetricNestedNormQuotientMap_isIso
      C σ hUV v hvContain
  have hpq : p = q :=
    (ConcreteCategory.bijective_of_isIso tₙ).1 hRestricted
  exact congrArg Subtype.val hpq

end ArithCoh.Archimedean
