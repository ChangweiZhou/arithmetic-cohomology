module

public import RequestProject.Jorgenson.Degeneration.TowerFay3Torus
public import RequestProject.Jorgenson.Degeneration.TowerFay3RadialStep
public import RequestProject.Jorgenson.Degeneration.TowerGlueTower
public import RequestProject.Jorgenson.Degeneration.TowerDualLevel

/-!
# Route D: (S1) on the fibre (`StepExactLoops`, `StepExact`) and the route-D tower from the
residuals alone

* **`stepExactLoops : TowerDual.StepExactLoops`** (the input-free gluing lemma): (S1) on the level
  relative to the loops of `T.mB` (`T.exact`), read as (S1) relative to the base readings
  `toBaseLoop` of the old loops `T.oldB.aE`, `T.oldB.bE` (`OldLoops.base_a`, `OldLoops.base_b`),
  gives (S1) on the fibre relative to Codex's loops `codexLoops L T m bNew` (pushed old loops,
  core circle, a neck closure `bNew` of the base arc) by the gluing lemma
  `smoothExactRel_fibre_of_periods` (`isNewLoop_of_closes` for `bNew`);
* `stepExact : StepExact` (`stepExact_of_stepExactLoops`);
* **`syncTower3' hR`**: the route-D tower over the flat torus from the step residuals only
  (`stepExact`, `stepRadial` discharged).
-/

@[expose] public noncomputable section

open Set Topology Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay3

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.TowerFay2
  ArithCoh.Jorgenson.Degeneration.TowerIntersectionSpike ArithCoh.Jorgenson.Degeneration.TowerGlue
  ArithCoh.Jorgenson.Degeneration.TowerDual

attribute [local instance] fiberChartedSpace

/-- **The input-free step requirement `StepExactLoops`, proved** (the gluing lemma,
§3 `smoothExact_fibre`): (S1) on the fibre relative to Codex's loops of `T.oldB` and a neck
closure `bNew` of the base arc. -/
theorem stepExactLoops : StepExactLoops := by
  intro g d L T m bNew hb
  -- the old exterior loops: A-loops, then B-loops
  let E : L.ι ⊕ L.ι → ArithCoh.Theta.EmbeddedLoop
      (openAtlas L.S L.B.exterior L.B.exterior_nonempty) :=
    Sum.elim T.oldB.aE T.oldB.bE
  have hS1 : SmoothExactRel L.S fun x => baseChartLoop (E x).toChartLoop := by
    have h : (fun x => baseChartLoop (E x).toChartLoop) = markingLoops T.mB := by
      funext x
      rcases x with i | i
      · change _ = (T.mB.a i).toChartLoop
        rw [T.oldB.base_a i]
        rfl
      · change _ = (T.mB.b i).toChartLoop
        rw [T.oldB.base_b i]
        rfl
    rw [h]
    exact T.exact
  have hnew := isNewLoop_of_closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom
    (T.base.N.parameter m) bNew hb
  refine smoothExactRel_fibre_of_periods L.he₁ L.he₂ (fun x => (E x).toChartLoop) hS1
    bNew.toChartLoop hnew (codexLoops L T.toTowerFay2 m bNew) ?_
  rintro ((i | i) | j)
  · exact ⟨Sum.inl (Sum.inl i), fun α => rfl⟩
  · exact ⟨Sum.inr (Sum.inl i), fun α => rfl⟩
  · refine Fin.cases ⟨Sum.inl (Sum.inr ()), fun α => rfl⟩
      (fun k => ⟨Sum.inr (Sum.inr ()), fun α => ?_⟩) j
    obtain rfl : k = 0 := Subsingleton.elim _ _
    rfl

/-- **Step requirement `StepExact`, proved** (from the input-free form). -/
theorem stepExact : StepExact := stepExact_of_stepExactLoops stepExactLoops

/-- **The route-D tower over the flat torus from the step residuals alone** (`StepExact` and
`StepRadial` discharged by `stepExact`, `stepRadial`). -/
def syncTower3' (hR : StepResiduals) (j r : ℕ) : FayLevel3 (1 + j) r :=
  syncTower3 hR stepExact stepRadial j r

theorem syncTower3'_eq (hR : StepResiduals) (j r : ℕ) :
    syncTower3' hR j r = syncLevel3 hR stepExact stepRadial torusFayLevel3 j r := rfl

end ArithCoh.Jorgenson.Degeneration.TowerFay3
