import RequestProject.Archimedean.ComplexFibreOriginalSymmetricQuotientTransition
import RequestProject.Archimedean.ComplexFibreOriginalSymmetricPairChartIdentification
import Mathlib.AlgebraicGeometry.OpenImmersion

/-!
# ORIGINAL nested ordered-pair chart restriction IS an open immersion

The prior iteration constructed the true equivariant original map
 r_UV:B_U=U×_C U → B_V=V×_C V
for ACTUAL affine curve opens U⊆V, and the corresponding
invariant quotient target transition t_UV:Q_U→Q_V.

This source proves the important original SOURCE geometry
needed for effective quotient-open comparison:
 r_UV is the genuine open immersion of the actual original
parameter chart B_U into B_V, not just an arbitrary equivariant
scheme morphism with two formal projection equations.

More precisely let j_U:B_U→B=X_C×_C X_C and j_V:B_V→B
be the original scheme open immersions constructed before.
The actual equality r_UV≫j_V=j_U follows from both true
ordered-pair projections and the canonical curve restriction
homOfLE≫V.ι=U.ι. Since both j_U,j_V are open immersions,
pinned IsOpenImmersion.of_comp implies r_UV is an open immersion.

Its underlying IMAGE is exactly the actual open subset of B_V
in which both original projection points lie in U, equivalently
j_V^{-1}(W_U). This includes nonclosed and nonreduced
scheme geometry, not merely selected ℂ-valued pairs.

This source does not yet infer t_UV is an open immersion:
the quotient target requires the invariant-principal
localization and gluing argument, not source openness alone.
No Lean/Lake/CI; source candidate U.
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

/-- ACTUAL original nested chart map r_UV is compatible
with the ORIGINAL global ordered-parameter immersion j_U,
not merely with the two relative curve projections. -/
theorem complexFibreOriginalSymmetricOrderedChartRestrict_toPair :
    complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV ≫
      complexFibreOriginalSymmetricOrderedChartToPair C σ V =
    complexFibreOriginalSymmetricOrderedChartToPair C σ U := by
  apply pullback.hom_ext
  · calc
      (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV ≫
          complexFibreOriginalSymmetricOrderedChartToPair C σ V) ≫
          complexFibreOriginalOrderedFirst C σ =
        (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV ≫
          complexFibreOriginalSymmetricOrderedChartFirst C σ V) ≫
          complexFibreOriginalSymmetricChartCurveInclusion C σ V := by
            rw [Category.assoc,
              complexFibreOriginalSymmetricOrderedChartToPair_first,
              ← Category.assoc]
      _ = (complexFibreOriginalSymmetricOrderedChartFirst C σ U ≫
            complexFibreOriginalSymmetricChartCurveRestrict C σ hUV) ≫
          complexFibreOriginalSymmetricChartCurveInclusion C σ V := by
            rw [complexFibreOriginalSymmetricOrderedChartRestrict_first]
      _ = complexFibreOriginalSymmetricOrderedChartFirst C σ U ≫
          complexFibreOriginalSymmetricChartCurveInclusion C σ U := by
            rw [Category.assoc, Scheme.homOfLE_ι]
      _ = complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫
          complexFibreOriginalOrderedFirst C σ :=
            (complexFibreOriginalSymmetricOrderedChartToPair_first C σ U).symm
  · calc
      (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV ≫
          complexFibreOriginalSymmetricOrderedChartToPair C σ V) ≫
          complexFibreOriginalOrderedSecond C σ =
        (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV ≫
          complexFibreOriginalSymmetricOrderedChartSecond C σ V) ≫
          complexFibreOriginalSymmetricChartCurveInclusion C σ V := by
            rw [Category.assoc,
              complexFibreOriginalSymmetricOrderedChartToPair_second,
              ← Category.assoc]
      _ = (complexFibreOriginalSymmetricOrderedChartSecond C σ U ≫
            complexFibreOriginalSymmetricChartCurveRestrict C σ hUV) ≫
          complexFibreOriginalSymmetricChartCurveInclusion C σ V := by
            rw [complexFibreOriginalSymmetricOrderedChartRestrict_second]
      _ = complexFibreOriginalSymmetricOrderedChartSecond C σ U ≫
          complexFibreOriginalSymmetricChartCurveInclusion C σ U := by
            rw [Category.assoc, Scheme.homOfLE_ι]
      _ = complexFibreOriginalSymmetricOrderedChartToPair C σ U ≫
          complexFibreOriginalOrderedSecond C σ :=
            (complexFibreOriginalSymmetricOrderedChartToPair_second C σ U).symm

/-- An actual OPEN IMMERSION of the two original ordered-pair
schemes, not an abstract map of finitely presented affine rings.
It is derived by cancelling the original ambient j_V immersion. -/
theorem complexFibreOriginalSymmetricOrderedChartRestrict_isOpenImmersion :
    IsOpenImmersion (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV) := by
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let jV := complexFibreOriginalSymmetricOrderedChartToPair C σ V
  letI : IsOpenImmersion jV :=
    complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ V
  haveI : IsOpenImmersion (r ≫ jV) := by
    rw [complexFibreOriginalSymmetricOrderedChartRestrict_toPair C σ hUV]
    exact complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ U
  exact IsOpenImmersion.of_comp r jV

/-- True range equality inside the actual original B_V:
the nested chart B_U occupies precisely the inverse image
of original ordered pair locus W_U along j_V. -/
theorem complexFibreOriginalSymmetricOrderedChartRestrict_range_eq :
    Set.range (complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV) =
      (complexFibreOriginalSymmetricOrderedChartToPair C σ V) ⁻¹ᵁ
        complexFibreOriginalSymmetricPairOpen C σ U := by
  let r := complexFibreOriginalSymmetricOrderedChartRestrict C σ hUV
  let jU := complexFibreOriginalSymmetricOrderedChartToPair C σ U
  let jV := complexFibreOriginalSymmetricOrderedChartToPair C σ V
  letI : IsOpenImmersion jV :=
    complexFibreOriginalSymmetricOrderedChartToPair_isOpenImmersion C σ V
  apply Set.Subset.antisymm
  · rintro y ⟨x, rfl⟩
    have hx : jU x ∈ complexFibreOriginalSymmetricPairOpen C σ U :=
      complexFibreOriginalSymmetricOrderedChartToPair_range_le_pairOpen C σ U ⟨x,rfl⟩
    change jV (r x) ∈ complexFibreOriginalSymmetricPairOpen C σ U
    rwa [← Scheme.Hom.comp_apply,
      complexFibreOriginalSymmetricOrderedChartRestrict_toPair C σ hUV,
      Scheme.Hom.comp_apply]
  · intro y hy
    have hpair : jV y ∈ complexFibreOriginalSymmetricPairOpen C σ U := hy
    have ⟨x,hx⟩ :=
      ((complexFibreOriginalSymmetricOrderedChartToPair_range_eq_pairOpen
        C σ U).symm ▸ hpair : jV y ∈ Set.range jU)
    refine ⟨x, ?_⟩
    apply jV.isOpenEmbedding.injective
    change jV (r x) = jV y
    rw [← Scheme.Hom.comp_apply,
      complexFibreOriginalSymmetricOrderedChartRestrict_toPair C σ hUV,
      Scheme.Hom.comp_apply]
    exact hx

end ArithCoh.Archimedean
