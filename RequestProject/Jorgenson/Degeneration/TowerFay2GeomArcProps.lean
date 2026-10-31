module

public import RequestProject.Jorgenson.Degeneration.TowerFay2GeomStep

/-!
# The arc conditions of the next level and the reduction of `StepResiduals`

* `image_of_isLiftOf`: an arc of the fibre which is a lift (`IsLiftOf`) of an arc `A` of the level
  lies over `A` (`extSet`);
* `nextArcProps_geom`: the avoidance and disjointness parts of `NextArcProps` (everything except
  the spin evenness of the lifted arcs) hold for **all** lifted pairs, from `arcR_avoid` and
  `arcs_disjoint` (the lifted marked charts of the next level are `extSet` of the reserved chart
  domains, `secondLevel_sources`);
* `StepArcSpin`: the remaining (spin) part of `StepArcProps`; `stepArcProps_of_spin`;
* **`stepResiduals_iff`**: `StepResiduals ↔ LevelAnalytic2 ∧ LiftBilinearMarked ∧ StepArcSpin`
  (the geometric residuals `NeckClosing`, `ClosurePeriods`, `StepRestrict` and the geometric part
  of `StepArcProps` are proved).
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

/-- **A lifted arc lies over the arc it lifts.** -/
theorem image_of_isLiftOf {L : TowerLevel g d} {T : TowerFay L} {m : ℕ} {R : BaseCharts L.X}
    {R' : BaseCharts (Fiber L.B (stepParam L T m))} {r r' : ℝ} {hr : 1 / 4 < r} {hr1 : r < 1}
    {hr' : 1 / 4 < r'} {hr1' : r' < 1}
    (A' : ArcGeom (stepFib L T m) R' r' hr' hr1') (A : ArcGeom L.S R r hr hr1)
    (h : IsLiftOf A' A) : A'.image ⊆ extSet L.B (stepParam L T m) A.image := by
  obtain ⟨hn, hj⟩ := h
  intro p hp
  obtain ⟨k, t, ht, rfl⟩ := mem_iUnion.mp hp
  obtain ⟨j, rfl⟩ : ∃ j, k = Fin.cast (congrArg (· + 1) hn.symm) j :=
    ⟨Fin.cast (congrArg (· + 1) hn) k, by ext; simp⟩
  have hm := A'.chain.mem (Fin.cast (congrArg (· + 1) hn.symm) j)
    (by simpa only [uIcc_of_le zero_le_one] using ht)
  have hm' := openChart_target_subset (stepFib L T m) R'.exterior R'.exterior_nonempty _ hm
  obtain ⟨hi, hc⟩ := hj j
  change ((stepFib L T m).chart (A'.chain.index (Fin.cast (congrArg (· + 1) hn.symm) j))).symm
    (A'.chain.curve (Fin.cast (congrArg (· + 1) hn.symm) j) t) ∈ _
  rw [hi, hc] at hm' ⊢
  have hm'' : A.chain.curve j t ∈ ((openAtlas L.S L.B.exterior L.B.exterior_nonempty).chart
      (A.chain.index j)).target := hm'
  refine ⟨((openAtlas L.S L.B.exterior L.B.exterior_nonempty).chart (A.chain.index j)).symm
    (A.chain.curve j t), ?_, rfl⟩
  change ((((openAtlas L.S L.B.exterior L.B.exterior_nonempty).chart (A.chain.index j)).symm
    (A.chain.curve j t) : L.B.exterior) : L.X) ∈ A.image
  rw [openChart_symm_val L.S _ _ _ hm'']
  exact mem_chainImage (toBaseChain L.S _ _ A.chain) j ht

section Next

variable (L : TowerLevel g (d + 1)) (T : TowerFay2 L) (m : ℕ)
  (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m)
  (LP : ∀ k, LiftedPair L T m I k)

theorem lp_image (k : Fin (d + 1)) :
    (LP k).arc.image ⊆ extSet L.B (stepParam L T.toTowerFay m) (T.arcs.arcR k).image :=
  image_of_isLiftOf _ _ (LP k).arc_lift

/-- **The avoidance and disjointness parts of `NextArcProps`**, for all lifted pairs. -/
theorem nextArcProps_geom :
    (∀ j : Fin d, (LP 0).arc.image ⊆
      (((L.step (stepParam L T.toTowerFay m)).res j).R.exterior :
        Set (L.step (stepParam L T.toTowerFay m)).X)) ∧
    (∀ j : Fin d, Disjoint (LP j.succ).arc.image
      (pairSources (L.step (stepParam L T.toTowerFay m)).B)) ∧
    (∀ j l : Fin d, j ≠ l → Disjoint (LP j.succ).arc.image
      (pairSources ((L.step (stepParam L T.toTowerFay m)).res l).R)) ∧
    ((∀ j : Fin d, Disjoint (LP 0).arc.image (LP j.succ).arc.image) ∧
      ∀ j l : Fin d, j ≠ l → Disjoint (LP j.succ).arc.image (LP l.succ).arc.image) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j l hjl => ?_, fun j => ?_, fun j l hjl => ?_⟩
  · refine (lp_image L T m I LP 0).trans (extSet_subset_secondLevel_exterior _ _ _ ?_)
    exact subset_exterior_of_disjoint _ (T.arcs.arcR_avoid 0 j.succ (Fin.succ_ne_zero j).symm)
  · change Disjoint _ (pairSources (secondLevelCharts (stepParam L T.toTowerFay m) (L.res 0)))
    rw [secondLevel_sources]
    exact (disjoint_extSet _ _ (T.arcs.arcR_avoid j.succ 0 (Fin.succ_ne_zero j))).mono_left
      (lp_image L T m I LP j.succ)
  · change Disjoint _ (pairSources (secondLevelCharts (stepParam L T.toTowerFay m) (L.res l.succ)))
    rw [secondLevel_sources]
    exact (disjoint_extSet _ _ (T.arcs.arcR_avoid j.succ l.succ
      (fun h => hjl (Fin.succ_injective _ h)))).mono_left (lp_image L T m I LP j.succ)
  · exact (disjoint_extSet _ _ (T.arcs.arcs_disjoint.2 0 j.succ (Fin.succ_ne_zero j).symm)).mono
      (lp_image L T m I LP 0) (lp_image L T m I LP j.succ)
  · exact (disjoint_extSet _ _ (T.arcs.arcs_disjoint.2 j.succ l.succ
      (fun h => hjl (Fin.succ_injective _ h)))).mono
      (lp_image L T m I LP j.succ) (lp_image L T m I LP l.succ)

end Next

/-- **Residual (spin part of `StepArcProps`).** For lifted pairs built on the input `I`, the
lifted arcs are spin even for the plumbed spin structure of the next level. -/
def StepArcSpin : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g (d + 1)) (T : TowerFay2 L) (m : ℕ)
    (I : FibreMarkingInput L.hcharts L.he₁ L.he₂ T.base.N T.base.P T.mB m) (_hI : I.char L.Q = 0),
    I.aE = T.oldB.aE → I.bE = T.oldB.bE →
    Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) I.bNew →
    ∀ LP : ∀ k, LiftedPair L T m I k,
      ArcSpinEven (L.step (stepParam L T.toTowerFay m)).hcharts
          (L.step (stepParam L T.toTowerFay m)).he₁
          (L.step (stepParam L T.toTowerFay m)).he₂ (L.step (stepParam L T.toTowerFay m)).Q
          (LP 0).arc.toArcGeom ∧
        ∀ j : Fin d, ArcSpinEven (L.step (stepParam L T.toTowerFay m)).hcharts
          ((L.step (stepParam L T.toTowerFay m)).res j).hr₁
          ((L.step (stepParam L T.toTowerFay m)).res j).hr₂
          (L.step (stepParam L T.toTowerFay m)).Q (LP j.succ).arc.toArcGeom

/-- `StepArcProps` from its spin part. -/
theorem stepArcProps_of_spin (h : StepArcSpin) : StepArcProps := by
  intro g d L T m I hI haE hbE hb LP
  obtain ⟨h1, h2⟩ := h L T m I hI haE hbE hb LP
  exact ⟨h1, h2, nextArcProps_geom L T m I LP⟩

/-- The spin part of `StepArcProps`. -/
theorem stepArcSpin_of_stepArcProps (h : StepArcProps) : StepArcSpin := by
  intro g d L T m I hI haE hbE hb LP
  obtain ⟨h1, h2, -⟩ := h L T m I hI haE hbE hb LP
  exact ⟨h1, h2⟩

/-- **The step residuals from the analytic ones and the spin part of the arc conditions**: the
geometric residuals `NeckClosing`, `ClosurePeriods`, `StepRestrict` and the geometric part of
`StepArcProps` are proved. -/
theorem stepResiduals_of (hA : LevelAnalytic2) (hB : LiftBilinearMarked) (hS : StepArcSpin) :
    StepResiduals :=
  ⟨neckClosing, closurePeriods, hA, stepRestrict, hB, stepArcProps_of_spin hS⟩

/-- **`StepResiduals ↔ LevelAnalytic2 ∧ LiftBilinearMarked ∧ StepArcSpin`.** -/
theorem stepResiduals_iff :
    StepResiduals ↔ LevelAnalytic2 ∧ LiftBilinearMarked ∧ StepArcSpin :=
  ⟨fun h => ⟨h.analytic, h.bilinear, stepArcSpin_of_stepArcProps h.arcProps⟩,
    fun h => stepResiduals_of h.1 h.2.1 h.2.2⟩

end ArithCoh.Jorgenson.Degeneration.TowerFay2
