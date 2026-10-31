module

public import RequestProject.Jorgenson.Degeneration.TowerFay3Data
public import RequestProject.Jorgenson.Degeneration.TowerFay2GeomArcProps

/-!
# Route D: radial avoidance at the next level (`StepRadial`)

For a lifted reserved pair `secondLevelCharts τ Rv`:

* its radial segments lie over the radial segments of `Rv.R` (`pairRadial_secondLevel_subset`);
* the radial segments of `Rv.R` avoid the marked chart domains of the base pair (fields of
  `ReservedCharts`), hence the neck avoids the lifted radial segments
  (`disjoint_neck_pairRadial_secondLevel`);
* a set over a set avoiding the radial segments of `Rv.R` avoids the lifted radial segments
  (`disjoint_extSet_pairRadial_secondLevel`).

Then every loop of the fibre marking `I.marking` (pushed old loops: `RadialAvoid.loopsR`; core
loop: in the neck; new B-loop: over the base arc, `RadialAvoid.arcB`, and the neck) avoids the
radial segments of every lifted pair `secondLevelCharts τ (L.res j)` (`marking_avoid_lifted`), and
the lifted base arc (a lift of `arcR 0`) avoids those of the lifted pairs `j.succ`
(`arcR_radial`). **`stepRadial : StepRadial`**.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay3

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.IteratedPlumbing
  ArithCoh.Jorgenson.Degeneration.Fay ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.TowerFay2
  ArithCoh.Jorgenson.Degeneration.TowerIntersectionSpike

attribute [local instance] fiberChartedSpace

/-! ### Radial segments of lifted pairs -/

section Lifted

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]
variable (B : BaseCharts X) (τ : Parameter) {S : FiniteHolAtlas X} (Rv : ReservedCharts B S)

/-- The radial segments of a lifted pair lie over the radial segments of the pair. -/
theorem pairRadial_secondLevel_subset :
    pairRadial (secondLevelCharts τ Rv) ⊆ extSet B τ (pairRadial Rv.R) := by
  rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
  · have ht : (x : ℂ) ∈ Rv.R.first.target := Rv.R.first_disk (by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hx.1]
      exact hx.2.le)
    refine ⟨_, ?_, (secondLevel_first_symm B τ Rv ht).symm⟩
    exact Or.inl ⟨x, hx, rfl⟩
  · have ht : (x : ℂ) ∈ Rv.R.second.target := Rv.R.second_disk (by
      rw [Metric.mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hx.1]
      exact hx.2.le)
    refine ⟨_, ?_, (secondLevel_second_symm B τ Rv ht).symm⟩
    exact Or.inr ⟨x, hx, rfl⟩

/-- The marked chart domains of a reserved pair avoid those of the base pair. -/
theorem reserved_pairSources_disjoint : Disjoint (pairSources Rv.R) (pairSources B) := by
  rw [pairSources, pairSources, Set.disjoint_union_left, Set.disjoint_union_right,
    Set.disjoint_union_right]
  exact ⟨⟨Rv.first_first, Rv.first_second⟩, ⟨Rv.second_first, Rv.second_second⟩⟩

/-- The neck avoids the radial segments of a lifted pair. -/
theorem disjoint_neck_pairRadial_secondLevel :
    Disjoint (Set.range (neckInclusion B τ)) (pairRadial (secondLevelCharts τ Rv)) :=
  ((disjoint_extSet_neck B τ ((reserved_pairSources_disjoint B Rv).mono_left
    (pairRadial_subset_pairSources Rv.R))).symm).mono_right
    (pairRadial_secondLevel_subset B τ Rv)

/-- A set over a set avoiding the radial segments of `Rv.R` avoids the lifted radial segments. -/
theorem disjoint_extSet_pairRadial_secondLevel {P : Set X} (h : Disjoint P (pairRadial Rv.R)) :
    Disjoint (extSet B τ P) (pairRadial (secondLevelCharts τ Rv)) :=
  (disjoint_extSet B τ h).mono_right (pairRadial_secondLevel_subset B τ Rv)

end Lifted

/-! ### The marking loops at the next level -/

variable {g d : ℕ}

section Marking

variable (L : TowerLevel g (d + 1)) (T : TowerFay3 L) (m : ℕ)
  (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m)
  (haE : I.aE = T.oldB.aE) (hbE : I.bE = T.oldB.bE)
  (hb : Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) I.bNew)

include haE hbE hb in
/-- **Every loop of the fibre marking avoids the radial segments of every lifted pair.** -/
theorem marking_avoid_lifted (j : Fin (d + 1)) (x : (L.ι ⊕ Unit) ⊕ (L.ι ⊕ Unit)) :
    Disjoint (chainImage (markingLoops I.marking x).chain)
      (pairRadial (secondLevelCharts (stepParam L T.toTowerFay m) (L.res j))) := by
  rcases x with (a | u) | (i | u)
  · exact (disjoint_extSet_pairRadial_secondLevel L.B _ (L.res j)
      (T.radial.loopsR j (Sum.inl a))).mono_left
      (image_marking_a_inl L T.toTowerFay2 m I haE a)
  · cases u
    exact (disjoint_neck_pairRadial_secondLevel L.B _ (L.res j)).mono_left
      (image_marking_a_inr L T.toTowerFay2 m I)
  · exact (disjoint_extSet_pairRadial_secondLevel L.B _ (L.res j)
      (T.radial.loopsR j (Sum.inr i))).mono_left
      (image_marking_b_inl L T.toTowerFay2 m I hbE i)
  · cases u
    exact (Disjoint.union_left (disjoint_extSet_pairRadial_secondLevel L.B _ (L.res j)
      (T.radial.arcB j)) (disjoint_neck_pairRadial_secondLevel L.B _ (L.res j))).mono_left
      (image_marking_b_inr L T.toTowerFay2 m I hb)

end Marking

/-- **Step requirement `StepRadial`, proved.** -/
theorem stepRadial : StepRadial := by
  intro g d L T m I hI haE hbE hb LP hprops
  refine ⟨fun x => marking_avoid_lifted L T m I haE hbE hb 0 x,
    fun k x => marking_avoid_lifted L T m I haE hbE hb k.succ x, fun k => ?_⟩
  exact (disjoint_extSet_pairRadial_secondLevel L.B _ (L.res k.succ)
    (arcR_radial T.toTowerFay2 (Fin.succ_ne_zero k).symm)).mono_left
    (lp_image L T.toTowerFay2 m I LP 0)

end ArithCoh.Jorgenson.Degeneration.TowerFay3
