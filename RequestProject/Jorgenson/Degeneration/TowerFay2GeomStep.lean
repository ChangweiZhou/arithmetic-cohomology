module

public import RequestProject.Jorgenson.Degeneration.TowerFay2GeomLift

/-!
# The restriction data of the step (`StepRestrict`)

For the input built on the old loops `T.oldB` and a neck closure of the base arc:

* every loop of `I.marking` lies in the exterior of every lifted reserved pair: the pushed old
  loops lie over the loops of `T.mB`, which are exterior loops of every reserved pair
  (`T.oldR k`); the core circle and the neck segment of the closure lie on the neck, which avoids
  the lifted reserved charts; the arc part of the closure lies over the base arc, which stays in
  the reserved exteriors (`arcB_avoid`);
* the reserved arcs lift (`liftArc`; they avoid the marked charts of the base pair,
  `arcR_avoidB`), and their lifts lie in the cut surface of `I.marking` (`arcR_cut`,
  `arcs_disjoint`, and `arcR_avoidB` against the neck).

**`stepRestrict : StepRestrict`**.
-/

@[expose] public noncomputable section

open Set Topology Filter
open scoped ContDiff Manifold

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerFay2

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.IteratedPlumbing
  ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Fay
  ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.Degeneration.FibreMarking
  ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.MarkingLift
  ArithCoh.Jorgenson.Degeneration.KernelSewing

attribute [local instance] fiberChartedSpace

variable {g d : ℕ}

section Images

variable (L : TowerLevel g d) (T : TowerFay2 L) (m : ℕ)
  (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m)

/-- The pushed old loops lie over the loops of `T.mB`. -/
theorem image_marking_a_inl (haE : I.aE = T.oldB.aE) (a : L.ι) :
    loopImage (I.marking.a (Sum.inl a)) ⊆ extSet L.B (stepParam L T.toTowerFay m)
      (loopImage (T.mB.a a)) := by
  have h := chainImage_exteriorChartChain L.B (stepParam L T.toTowerFay m) L.hcharts L.hfirst
    L.hsecond (I.aE a).chain
  rw [T.oldB.base_a a, ← haE]
  exact h

theorem image_marking_b_inl (hbE : I.bE = T.oldB.bE) (i : L.ι) :
    loopImage (I.marking.b (Sum.inl i)) ⊆ extSet L.B (stepParam L T.toTowerFay m)
      (loopImage (T.mB.b i)) := by
  have h := chainImage_exteriorChartChain L.B (stepParam L T.toTowerFay m) L.hcharts L.hfirst
    L.hsecond (I.bE i).chain
  rw [T.oldB.base_b i, ← hbE]
  exact h

theorem image_marking_a_inr :
    loopImage (I.marking.a (Sum.inr ())) ⊆
      Set.range (neckInclusion L.B (stepParam L T.toTowerFay m)) :=
  chainImage_coreLoop L.B _ L.hcharts L.hfirst L.hsecond

theorem image_marking_b_inr
    (hb : Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) I.bNew) :
    loopImage (I.marking.b (Sum.inr ())) ⊆
      extSet L.B (stepParam L T.toTowerFay m) T.arcs.arcB.image ∪
        Set.range (neckInclusion L.B (stepParam L T.toTowerFay m)) :=
  chainImage_closes L.hcharts L.he₁ L.he₂ _ T.arcs.arcB.toArcGeom I.bNew hb

/-- The loops of the marking of `T.mB` lie in every reserved exterior. -/
theorem mB_a_image_reserved (k : Fin d) (a : L.ι) :
    loopImage (T.mB.a a) ⊆ ((L.res k).R.exterior : Set L.X) := by
  rw [(T.oldR k).base_a a]
  exact chainImage_toBaseChain_subset _

theorem mB_b_image_reserved (k : Fin d) (i : L.ι) :
    loopImage (T.mB.b i) ⊆ ((L.res k).R.exterior : Set L.X) := by
  rw [(T.oldR k).base_b i]
  exact chainImage_toBaseChain_subset _

variable (haE : I.aE = T.oldB.aE) (hbE : I.bE = T.oldB.bE)
  (hb : Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) I.bNew)
  (k : Fin d)

include haE in
theorem marking_a_lifted_exterior (a : L.ι ⊕ Unit) :
    loopImage (I.marking.a a) ⊆ ((liftedR L T.toTowerFay m k).exterior :
      Set (Fiber L.B (stepParam L T.toTowerFay m))) := by
  cases a with
  | inl a =>
    exact (image_marking_a_inl L T m I haE a).trans
      (extSet_subset_secondLevel_exterior _ _ _ (mB_a_image_reserved L T k a))
  | inr u =>
    cases u
    exact (image_marking_a_inr L T m I).trans (neck_subset_secondLevel_exterior _ _)

include hbE hb in
theorem marking_b_lifted_exterior (i : L.ι ⊕ Unit) :
    loopImage (I.marking.b i) ⊆ ((liftedR L T.toTowerFay m k).exterior :
      Set (Fiber L.B (stepParam L T.toTowerFay m))) := by
  cases i with
  | inl i =>
    exact (image_marking_b_inl L T m I hbE i).trans
      (extSet_subset_secondLevel_exterior _ _ _ (mB_b_image_reserved L T k i))
  | inr u =>
    cases u
    refine (image_marking_b_inr L T m I hb).trans (union_subset ?_
      (neck_subset_secondLevel_exterior _ _))
    exact extSet_subset_secondLevel_exterior _ _ _ (T.arcs.arcB_avoid k)

/-- The lifted reserved arc. -/
abbrev stepArc : ArcGeom (stepFib L T.toTowerFay m) (liftedR L T.toTowerFay m k) (T.res k).r
    (T.res k).hr (T.res k).hr1 :=
  liftArc L.B (stepParam L T.toTowerFay m) L.hcharts L.hfirst L.hsecond (L.res k)
    (T.arcs.arcR k).toArcGeom (T.arcs.arcR_avoidB k)

theorem stepArc_lift : IsLiftOf (stepArc L T m k) (T.arcs.arcR k).toArcGeom :=
  ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩

theorem disjoint_ext_neck_reserved (k : Fin d) :
    Disjoint (extSet L.B (stepParam L T.toTowerFay m) (T.arcs.arcR k).image)
      (Set.range (neckInclusion L.B (stepParam L T.toTowerFay m))) :=
  disjoint_extSet_neck _ _ (T.arcs.arcR_avoidB k)

include haE hbE hb in
theorem stepArc_cut (i : L.ι ⊕ Unit) :
    Disjoint (stepArc L T m k).image (loopImage (I.marking.a i)) ∧
      Disjoint (stepArc L T m k).image (loopImage (I.marking.b i)) := by
  have hA := liftArc_image L.B (stepParam L T.toTowerFay m) L.hcharts L.hfirst L.hsecond
    (L.res k) (T.arcs.arcR k).toArcGeom (T.arcs.arcR_avoidB k)
  cases i with
  | inl i =>
    exact ⟨((disjoint_extSet _ _ (T.arcs.arcR_cut k i).1).mono hA
      (image_marking_a_inl L T m I haE i)),
      ((disjoint_extSet _ _ (T.arcs.arcR_cut k i).2).mono hA
      (image_marking_b_inl L T m I hbE i))⟩
  | inr u =>
    cases u
    refine ⟨(disjoint_ext_neck_reserved L T m k).mono hA (image_marking_a_inr L T m I), ?_⟩
    refine Disjoint.mono hA (image_marking_b_inr L T m I hb) (Disjoint.union_right ?_
      (disjoint_ext_neck_reserved L T m k))
    exact disjoint_extSet _ _ (T.arcs.arcs_disjoint.1 k).symm

/-- **The restriction data of the `k`-th reserved pair.** -/
def stepRestrictData : RestrictData L T m I k where
  aE a := restrictLoop _ _ (I.marking.a a)
    (pts_of_chainImage _ (marking_a_lifted_exterior L T m I haE k a))
  bE i := restrictLoop _ _ (I.marking.b i)
    (pts_of_chainImage _ (marking_b_lifted_exterior L T m I hbE hb k i))
  base_a _ := rfl
  base_b _ := rfl
  arc := stepArc L T m k
  arc_lift := stepArc_lift L T m k
  arc_cut := stepArc_cut L T m I haE hbE hb k

end Images

/-- **Residual `StepRestrict`, proved.** -/
theorem stepRestrict : StepRestrict := by
  intro g d L T m I haE hbE hb k
  exact ⟨stepRestrictData L T m I haE hbE hb k⟩

end ArithCoh.Jorgenson.Degeneration.TowerFay2
