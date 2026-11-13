module

public import RequestProject.Archimedean.ThetaFamily.AbelFiniteCoverQuotient

/-!
# Finite generation of the actual integral periods

Modulo the finite compact-overlap transition span, the anchored local lifts
glue. A subdivision subordinate to the finite inner-disk cover telescopes
the original path integral to the difference of its global quotient values.
Based loops therefore vanish in this quotient, proving that the finite
transition periods generate the entire actual integer-period module.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped BigOperators

namespace ArithCoh.Archimedean.ThetaFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "V" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth →ₗ[ℂ] ℂ
local instance abelFiniteGenerationPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable [ConnectedSpace (ComplexRationalPoint C σ)]

/-- Every actual path telescopes in the quotient by the finite transition span. -/
theorem abelPathIntegral_mkQ_eq (p : ComplexRationalPoint C σ)
    (F : Finset (AbelCompactChartDisk C σ hSmooth))
    (hF : ∀ q : ComplexRationalPoint C σ, ∃ D ∈ F,
      q ∈ (D.inner C σ hSmooth).domain C σ hSmooth)
    {x y : ComplexRationalPoint C σ} (γ : Path x y) :
    (abelFiniteTransitionSpan C σ hSmooth p F).mkQ (abelPathIntegral C σ hSmooth γ) =
      abelCoverQuotientValue C σ hSmooth p F hF y -
        abelCoverQuotientValue C σ hSmooth p F hF x := by
  obtain ⟨t, n, d, h0, hn, hm, hd⟩ := exists_abelFiniteCoverPathSubdivision C σ hSmooth F hF γ
  let S : AbelPathSubdivision C σ hSmooth γ := {
    time := t
    length := n
    first := h0
    last := hn
    monotone := hm
    disk := fun j => (d j).val.outer
    subordinate := fun j u hu => (d j).val.core_subset_outer C σ hSmooth
      ((d j).val.inner_subset_core C σ hSmooth (hd j hu)) }
  let L := abelFiniteTransitionSpan C σ hSmooth p F
  let f := fun k => abelCoverQuotientValue C σ hSmooth p F hF (γ (t k))
  have hs (j : Fin n) : L.mkQ (S.segmentIncrement j) = f (j.val + 1) - f j.val := by
    have hx : γ (t j.val) ∈ (d j).val.core C σ hSmooth :=
      (d j).val.inner_subset_core C σ hSmooth (hd j ⟨le_rfl, hm (Nat.le_succ _)⟩)
    have hy : γ (t (j.val + 1)) ∈ (d j).val.core C σ hSmooth :=
      (d j).val.inner_subset_core C σ hSmooth (hd j ⟨hm (Nat.le_succ _), le_rfl⟩)
    have hi := anchoredLocalAbelLift_increment C σ hSmooth p (d j).val.outer
      ⟨γ (t j.val), (d j).val.core_subset_outer C σ hSmooth hx⟩
      ⟨γ (t (j.val + 1)), (d j).val.core_subset_outer C σ hSmooth hy⟩
      (γ.subpath (t j.val) (t (j.val + 1))) (S.subpath_range j)
    have hi' : anchoredLocalAbelLift C σ hSmooth p (d j).val.outer
        ⟨γ (t (j.val + 1)), (d j).val.core_subset_outer C σ hSmooth hy⟩ -
      anchoredLocalAbelLift C σ hSmooth p (d j).val.outer
        ⟨γ (t j.val), (d j).val.core_subset_outer C σ hSmooth hx⟩ =
        S.segmentIncrement j :=
      hi.trans (abelPathIntegral_eq_chartIncrement C σ hSmooth _ _ (S.subpath_range j))
    rw [← hi', map_sub]
    exact congrArg₂ (fun a b : V ⧸ L => a - b)
      (abelCoverQuotientValue_eq C σ hSmooth p F hF (d j).val (d j).property _ hy).symm
      (abelCoverQuotientValue_eq C σ hSmooth p F hF (d j).val (d j).property _ hx).symm
  rw [abelPathIntegral_eq_sum C σ hSmooth γ S]
  change L.mkQ (∑ j : Fin n, S.segmentIncrement j) = _
  rw [map_sum]
  calc
    (∑ j : Fin n, L.mkQ (S.segmentIncrement j)) =
        ∑ j : Fin n, (f (j.val + 1) - f j.val) := Finset.sum_congr rfl (fun j _ => hs j)
    _ = ∑ j ∈ Finset.range n, (f (j + 1) - f j) := Fin.sum_univ_eq_sum_range (fun j => f (j + 1) - f j) n
    _ = f n - f 0 := Finset.sum_range_sub f n
    _ = _ := by simp only [f, h0, hn, γ.source, γ.target]

/-- The finite actual transition span is exactly the original period module. -/
theorem abelFiniteTransitionSpan_eq_periods (p : ComplexRationalPoint C σ)
    (F : Finset (AbelCompactChartDisk C σ hSmooth))
    (hF : ∀ q : ComplexRationalPoint C σ, ∃ D ∈ F,
      q ∈ (D.inner C σ hSmooth).domain C σ hSmooth) :
    abelFiniteTransitionSpan C σ hSmooth p F = abelIntegralPeriods C σ hSmooth p := by
  apply le_antisymm (abelFiniteTransitionSpan_le_periods C σ hSmooth p F)
  intro v hv
  obtain ⟨γ, rfl⟩ := (mem_abelIntegralPeriods_iff C σ hSmooth p v).mp hv
  apply (Submodule.Quotient.mk_eq_zero (p := abelFiniteTransitionSpan C σ hSmooth p F)).mp
  exact (abelPathIntegral_mkQ_eq C σ hSmooth p F hF γ).trans (sub_self _)

/-- Finite generation is derived for the actual loop-period image. -/
theorem abelIntegralPeriods_fg (p : ComplexRationalPoint C σ) :
    (abelIntegralPeriods C σ hSmooth p).FG := by
  obtain ⟨F, hF⟩ := exists_finite_abelCompactChartDisk_cover C σ hSmooth
  rw [← abelFiniteTransitionSpan_eq_periods C σ hSmooth p F hF]
  exact abelFiniteTransitionSpan_fg C σ hSmooth p F

end ArithCoh.Archimedean.ThetaFamily
