import TemperedFundamentalGroups.Andre.HeightW
import TemperedFundamentalGroups.Topology.HeightBound
import TemperedFundamentalGroups.Andre.Transport

/-!
# A genuine finite arc bound on each fixed original model

The fixed model has finitely many component labels. Choose one finite tree walk for each
realized pair of labels. The existing incidence-word lifting theorem copies that walk from
ANY other component lift with the same source label and preserves its weight. Taking the
finite maximum gives a bound independent of the source and target tree lifts.

The target is some lift with the requested component label, not a preassigned vertex and
not automatically the vertex of a geometric endpoint. This is a fixed-model bound; it does
not assert endpoint-compatible lifts under every model refinement or a tempered path.
-/
noncomputable section
universe u v
open Set CategoryTheory AlgebraicGeometry Pi1.Orbifold TopologicalSpace
open TemperedFundamentalGroups TemperedFundamentalGroups.CurveConfig
open scoped ENNReal

namespace Iut.SourceFaithful.LocalTemperedLevelArcBound

section Tree
variable {Z : Type u} [TopologicalSpace Z] {ι : Type v} [Finite ι]
  {C : CurveConfig Z ι} {r : ι}

/-- A finite family of incidence-word walks bounds the cost of reaching every realized
component LABEL from every component lift in the original universal tree. -/
theorem uniform_component_walk_bound {w : Z → ℝ≥0∞} (hw : ∀ z, w z ≠ ⊤) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ a b : C.Tree r, IsComp a → IsComp b →
      ∃ L, PWalk a L ∧ cost w L ≤ B ∧ lab (pend a L) = lab b := by
  classical
  haveI := Fintype.ofFinite ι
  have hloc : ∀ ij : ι × ι, ∃ c : ℝ≥0∞, c ≠ ⊤ ∧
      ∀ a b : C.Tree r, IsComp a → IsComp b → lab a = ij.1 → lab b = ij.2 →
        ∃ L, PWalk a L ∧ cost w L ≤ c ∧ lab (pend a L) = lab b := by
    rintro ⟨i,j⟩
    by_cases hi : ∃ a₀ : C.Tree r, IsComp a₀ ∧ lab a₀ = i
    · by_cases hj : ∃ b₀ : C.Tree r, IsComp b₀ ∧ lab b₀ = j
      · obtain ⟨a₀,ha₀,hia₀⟩ := hi
        obtain ⟨b₀,hb₀,hjb₀⟩ := hj
        obtain ⟨L,hL,hLe⟩ := exists_pWalk_of_isComp ha₀ hb₀
        refine ⟨cost w L,cost_ne_top hw L,?_⟩
        intro a b ha hb hia hjb
        have haa : lab a = lab a₀ := hia.trans hia₀.symm
        obtain ⟨T,hT,hTL⟩ := exists_pWalk_labW (labW L) ha
          (haa ▸ incWalk_labW ha₀ hL)
        have hlast : lab (pend a T) = lab (pend a₀ L) := by
          rw [← lastLab_labW,← lastLab_labW,hTL,haa]
        refine ⟨T,hT,?_,hlast.trans ((congrArg lab hLe).trans (hjb₀.trans hjb.symm))⟩
        rw [← sum_labW w ha hT,← sum_labW w ha₀ hL,hTL]
      · exact ⟨0,ENNReal.zero_ne_top,fun a b ha hb hia hjb =>
          (hj ⟨b,hb,hjb⟩).elim⟩
    · exact ⟨0,ENNReal.zero_ne_top,fun a b ha hb hia hjb =>
        (hi ⟨a,ha,hia⟩).elim⟩
  choose c hc hwalk using hloc
  refine ⟨Finset.univ.sup c,?_,?_⟩
  · exact ((Finset.sup_lt_iff ENNReal.zero_lt_top).2 fun ij _ => (hc ij).lt_top).ne
  · intro a b ha hb
    obtain ⟨L,hL,hcost,hlab⟩ := hwalk (lab a,lab b) a b ha hb rfl rfl
    exact ⟨L,hL,hcost.trans (Finset.le_sup (f := c) (Finset.mem_univ _)),hlab⟩

end Tree

section OriginalModel
variable {K : Type u} [Field K] {O : ValuationSubring K}
  {R : Type u} [CommRing R] [Algebra K R] {A : Type u} [Group A] [MulSemiringAction A R]
  {x : R} {X : TempObj O R A}

/-- The bound applies to the SAME W-model tree and the SAME original thickness weights;
no rank-one interpretation of either geometric-endpoint valuation is needed. -/
theorem fixed_model_walk_bound (P : Pres x X) (ϖ : O) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ a b : (curveConfig P.Lv.Z P.hdim).Tree (universalCovering.root P.hdim P.z₀),
        IsComp a → IsComp b →
          ∃ L, PWalk a L ∧ cost (P.D.weight ϖ) L ≤ B ∧ lab (pend a L) = lab b :=
  uniform_component_walk_bound (WData.weight_ne_top P.D ϖ)

/-- The endpoint label can be aligned with an arbitrary target component lift by an
ACTUAL deck automorphism of the SAME original cover. This is the precise fixed-model
input used by `Pres.exists_iso_over` when lifting the arc through a refinement. -/
theorem fixed_model_deck_arc_bound (P : Pres x X) (ϖ : O) :
    ∃ B : ℝ≥0∞, B ≠ ⊤ ∧
      ∀ a b : (curveConfig P.Lv.Z P.hdim).Tree (universalCovering.root P.hdim P.z₀),
        IsComp a → IsComp b →
          ∃ D : P.U ≅ P.U, D.hom.ψ = 𝟙 _ ∧
            ∃ L, PWalk a L ∧ cost (P.D.weight ϖ) L ≤ B ∧
              covMap P P D.hom (gen b) = gen (pend a L) := by
  obtain ⟨B,hB,hwalk⟩ := fixed_model_walk_bound P ϖ
  refine ⟨B,hB,?_⟩
  intro a b ha hb
  obtain ⟨L,hL,hcost,hlab⟩ := hwalk a b ha hb
  obtain ⟨i,hi⟩ := hb
  obtain ⟨j,hj⟩ := hL.isComp_pend ha
  have hji : j = i := by
    rw [lab_of hj,lab_of hi] at hlab
    exact hlab
  have hj' : (pend a L).1.head? = some (.inl i) := hji ▸ hj
  obtain ⟨D,hD,hmove⟩ := P.exists_deck hi hj'
  exact ⟨D,hD,L,hL,hcost,hmove⟩

end OriginalModel
end Iut.SourceFaithful.LocalTemperedLevelArcBound

#print axioms Iut.SourceFaithful.LocalTemperedLevelArcBound.uniform_component_walk_bound
#print axioms Iut.SourceFaithful.LocalTemperedLevelArcBound.fixed_model_walk_bound
#print axioms Iut.SourceFaithful.LocalTemperedLevelArcBound.fixed_model_deck_arc_bound
