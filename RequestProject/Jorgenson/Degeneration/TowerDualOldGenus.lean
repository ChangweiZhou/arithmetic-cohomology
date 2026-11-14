module

public import RequestProject.Jorgenson.Degeneration.TowerDualFormsBase

/-!
# Route D (part (a)): the genus of a `TowerFay3` level

**`towerFay3_genus`**: `genus L.S = card L.ι` for every level with route-D data `T`:

* `≤`: (S1) relative to the marking loops makes the real period map
  `holForms L.S → ℝ^{ι ⊕ ι}` injective (`rePeriodMap_injective`), and `dim_ℝ = 2 · genus`;
* `≥`: the first-kind basis `T.base.F` of the base seed data has A-periods `δ` on the A-loops of
  the marking (compatibility `T.oldB`), so it is linearly independent.

Hence the dual basis `dualBasisOfMarking` and the Hodge input exist on every level
(`towerFay3_card`, `towerFay3_hodge`).
-/

@[expose] public noncomputable section

open Set

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDualForms

open ArithCoh.Theta ArithCoh.Jorgenson.Surface
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.FibreMarking ArithCoh.Jorgenson.Degeneration.PairTower
  ArithCoh.Jorgenson.Degeneration.TowerFay2 ArithCoh.Jorgenson.Degeneration.TowerFay3
  ArithCoh.Jorgenson.Degeneration.TowerIntersectionSpike ArithCoh.Jorgenson.Degeneration.MarkingLift

variable {g d : ℕ}

/-- Equal chains up to a length cast have equal integrals. -/
theorem chartChain_integral_cast {X : Type} [TopologicalSpace X] {S : FiniteHolAtlas X} {n m : ℕ}
    (h : n = m) (C : ChartChain S n) (C' : ChartChain S m) (hc : h ▸ C = C')
    (ω : Differential S ℂ) : C.integral ω = C'.integral ω := by
  subst h
  subst hc
  rfl

theorem toBaseChain_integral {X : Type} [TopologicalSpace X] {S : FiniteHolAtlas X}
    {U : TopologicalSpace.Opens X} {hU : Nonempty U} {n : ℕ} (C : ChartChain (openAtlas S U hU) n)
    (ω : Differential S ℂ) : (toBaseChain S U hU C).integral ω = C.integral (restrict ω U hU) := by
  unfold ChartChain.integral period
  rfl

/-- The A-periods of the first-kind basis of the base seed data on the marking's A-loops. -/
theorem chainIntegral_markingA_firstKind (L : TowerLevel g d) (T : TowerFay2 L) (b a : L.ι) :
    chainIntegral L.S (T.mB.a b).toChartLoop (differentialToHolForm L.S (T.base.F.form a)) =
      if b = a then 1 else 0 := by
  rw [chainIntegral_differentialToHolForm, T.oldB.base_a b]
  obtain ⟨h, hc⟩ := T.oldB.fay_a b
  rw [← T.base.F.normalized b a]
  change (toBaseChain L.S L.B.exterior L.B.exterior_nonempty (T.oldB.aE b).chain).integral _ = _
  rw [toBaseChain_integral]
  exact chartChain_integral_cast h _ _ hc _

/-- **The genus of a `TowerFay3` level is `card L.ι`.** -/
theorem towerFay3_genus (L : TowerLevel g d) (T : TowerFay3 L) :
    genus L.S = Fintype.card L.ι := by
  haveI := holForms_finiteDimensional L.S
  apply le_antisymm
  · have hinj := rePeriodMap_injective (markingLoops T.mB) T.exact
    have h := LinearMap.finrank_le_finrank_of_injective hinj
    rw [finrank_real_of_complex, Module.finrank_fintype_fun_eq_card, Fintype.card_sum] at h
    unfold genus
    omega
  · have hli : LinearIndependent ℂ fun a : L.ι =>
        differentialToHolForm L.S (T.base.F.form a) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc b
      have h := congrArg (chainIntegral L.S (T.mB.a b).toChartLoop) hc
      simp only [map_sum, map_smul, map_zero, smul_eq_mul,
        chainIntegral_markingA_firstKind L T.toTowerFay2 b, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
      exact h
    exact hli.fintype_card_le_finrank

theorem towerFay3_card (L : TowerLevel g d) (T : TowerFay3 L) :
    Fintype.card (L.ι ⊕ L.ι) = 2 * genus L.S := by
  rw [towerFay3_genus L T, Fintype.card_sum]; ring

/-- **The Hodge input on a `TowerFay3` level.** -/
theorem towerFay3_hodge (L : TowerLevel g d) (T : TowerFay3 L) :
    HodgeDecompositionExistsSmooth L.S :=
  T.hodge ((towerFay3_genus L T).trans L.card)

end ArithCoh.Jorgenson.Degeneration.TowerDualForms
