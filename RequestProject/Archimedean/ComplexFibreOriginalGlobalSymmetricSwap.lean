import RequestProject.Archimedean.ComplexFibreOriginalGlobalSymmetricSurjective
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairChartIdentification
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricChartGeometry
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairQuotientChart
import Mathlib.AlgebraicGeometry.Gluing

/-!
# The actual GLOBAL original quotient map is invariant under the ORIGINAL swap

The true original ordered-pair base is
  B = X_C ×_(Spec ℂ) X_C.
The original factor transposition τ_B:B→B was constructed and
proved an involution from the genuine scheme pullback projections
in ComplexFibreOriginalOrderedUniversalDoubleSwap.

Each TRUE original affine curve U yields a real ordered-product
open immersion j_U:B_U=U×_ℂU→B and the actual factor
exchange τ_U:B_U→B_U. The earlier source proves the LITERAL
scheme equality
  τ_U≫j_U = j_U≫τ_B.
Each finite original local invariant quotient
  q_U:B_U→Q_U=Spec Γ(B_U)^τU
is also genuinely swap-invariant:
  τ_U≫q_U=q_U.

Iteration 61 produced the SAME actual global map
  q:B→𝒬_glued
with chart identity
  j_U≫q=q_U≫ι_U,
where ι_U:Q_U→𝒬_glued is the real scheme chart immersion.

The first missing global categorical-quotient predecessor
is to prove τ_B≫q=q AS SCHEME MORPHISMS, not only on
geometric complex-valued pairs. We first derive the equality
after every j_U from the two existing *scheme* covariance
equations. The genuine Zariski opens W_U=image(j_U)
cover ALL of B, including generic and nonclosed points.
Each j_U is isomorphic to W_U.toScheme, so this local
equation transports to W_U.ι. Pinned
Scheme.hom_ext_of_forall then glues those local equalities
into the global scheme-morphism equality.

This is GLOBAL swap invariance of the exact actual q,
not yet the categorical quotient/coequalizer universal
property or the descent of the original Cartier double.

Source U, no Lean/Lake/CI/parser/kernel/axiom acceptance.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Exact original global q swap invariance on the genuine
source affine-product chart j_U:B_U→B. This is an equality
of WHOLE scheme morphisms, including nonreduced structure. -/
theorem complexFibreOriginalGlobalSymmetricQuotient_chart_swap
    (U : (complexFibre C σ).affineOpens) :
    complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫
      (complexFibreOriginalOrderedPairSwap C σ ≫
        complexFibreOriginalGlobalSymmetricQuotient C σ) =
    complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫
      complexFibreOriginalGlobalSymmetricQuotient C σ := by
  letI := complexFibreOriginalSymmetricOrderedChartAlgebra C σ U
  let j := complexFibreOriginalSymmetricOrderedChartToPair C σ U
  let τB := complexFibreOriginalOrderedPairSwap C σ
  let τU := complexFibreOriginalSymmetricOrderedChartSwap C σ U
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  let qU := complexFibreOriginalSymmetricPairQuotientChart C σ U
  let iU := complexFibreOriginalSymmetricGluedChart C σ U
  have hnat := complexFibreOriginalSymmetricOrderedChartSwap_natural C σ U
  have hlocal := complexFibreOriginalSymmetricPairQuotientChart_swap_invariant C σ U
  have hchart := complexFibreOriginalGlobalSymmetricQuotient_chart C σ U
  calc
    j ≫ (τB ≫ q) = (j ≫ τB) ≫ q := by rw [Category.assoc]
    _ = (τU ≫ j) ≫ q := by rw [← hnat]
    _ = τU ≫ (j ≫ q) := by rw [Category.assoc]
    _ = τU ≫ (qU ≫ iU) := by rw [hchart]
    _ = (τU ≫ qU) ≫ iU := by rw [Category.assoc]
    _ = qU ≫ iU := by rw [hlocal]
    _ = j ≫ q := hchart.symm

/-- Full GLOBAL swap invariance of the SAME original scheme
morphism q:B=X_C×X_C→𝒬_glued, proven by the original
Zariski affine pair cover and genuine scheme-map locality.

No global quotient universal property is assumed. -/
theorem complexFibreOriginalGlobalSymmetricQuotient_swap_invariant :
    complexFibreOriginalOrderedPairSwap C σ ≫
      complexFibreOriginalGlobalSymmetricQuotient C σ =
    complexFibreOriginalGlobalSymmetricQuotient C σ := by
  let τB := complexFibreOriginalOrderedPairSwap C σ
  let q := complexFibreOriginalGlobalSymmetricQuotient C σ
  apply Scheme.hom_ext_of_forall (τB ≫ q) q
  intro x
  obtain ⟨U,hU⟩ := complexFibreOriginalSymmetricPairOpen_exists C σ x
  let W := complexFibreOriginalSymmetricPairOpen C σ U
  let j := complexFibreOriginalSymmetricOrderedChartToPair C σ U
  letI : IsOpenImmersion j :=
    complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ U
  let e := complexFibreOriginalSymmetricPairChartIso C σ U
  have he : e.inv ≫ j = W.ι := by
    change (IsOpenImmersion.isoOfRangeEq j W.ι
      (complexFibreOriginalSymmetricOrderedChartToPair_range_eq_pairOpen
        C σ U)).inv ≫ j = W.ι
    exact IsOpenImmersion.isoOfRangeEq_inv_fac j W.ι
      (complexFibreOriginalSymmetricOrderedChartToPair_range_eq_pairOpen C σ U)
  have hj :
      j ≫ (τB ≫ q) = j ≫ q :=
    complexFibreOriginalGlobalSymmetricQuotient_chart_swap C σ U
  refine ⟨W,hU,?_⟩
  calc
    W.ι ≫ (τB ≫ q) = (e.inv ≫ j) ≫ (τB ≫ q) := by rw [he]
    _ = (e.inv ≫ j) ≫ q := by rw [Category.assoc, hj]
    _ = W.ι ≫ q := by rw [he]

end ArithCoh.Archimedean
