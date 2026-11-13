module

public import RequestProject.Jorgenson.Degeneration.TowerDualFormsTower
public import RequestProject.Jorgenson.Degeneration.TowerDualFormsChordNear
public import RequestProject.Jorgenson.Degeneration.TowerFay3Exact

/-!
# Route D: the residual `FibreDualResidual'` reduced to the old family and an avoidance property

Part (b) (`NeckDual`) is proved (`neckDual_of_closes`); part (c) (`ChordSupportDual`) is reduced
by the near chord realization (`chordSupportDual_of_disjoint`) to the **avoidance** of the old
loops by the new B-loop on the fibre (`BNewAvoidsOld`). Remaining: `OldDualResidual` (part (a))
and `BNewAvoidsOld`.
-/

@[expose] public noncomputable section

open Set Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDualForms

open ArithCoh.Theta ArithCoh.Jorgenson.Surface
  ArithCoh.Jorgenson.Degeneration.Plumbing ArithCoh.Jorgenson.Degeneration.PairTower
  ArithCoh.Jorgenson.Degeneration.TowerFay2 ArithCoh.Jorgenson.Degeneration.TowerFay3
  ArithCoh.Jorgenson.Degeneration.TowerDual

attribute [local instance] fiberChartedSpace

/-- **Residual (a)**: the transferred old dual forms. -/
def OldDualResidual : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay3 L), ∀ᶠ m in atTop,
    ∀ bNew : EmbeddedLoop (stepFib L T.toTowerFay m),
      Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) bNew →
      ∀ P : SmoothChartPartition (stepFib L T.toTowerFay m),
        Nonempty (OldDual P (codexLoops L T.toTowerFay2 m bNew))

/-- **Residual (c′)**: every neck closure `bNew` misses the pushed old loops on the fibre. -/
def BNewAvoidsOld : Prop :=
  ∀ {g d : ℕ} (L : TowerLevel g d) (T : TowerFay3 L), ∀ᶠ m in atTop,
    ∀ bNew : EmbeddedLoop (stepFib L T.toTowerFay m),
      Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) bNew →
      ∀ x, Disjoint (chainImage (codexLoops L T.toTowerFay2 m bNew bnew).chain)
        (chainImage (codexLoops L T.toTowerFay2 m bNew (old x)).chain)

/-- **`FibreDualResidual'` from residual (a) and the avoidance (c′)** (part (b) proved). -/
theorem fibreDualResidual'_of (hO : OldDualResidual) (hA : BNewAvoidsOld) :
    FibreDualResidual' := by
  intro g d L T
  filter_upwards [hO L T, hA L T] with m hO hA bNew hb P
  exact ⟨hO bNew hb P, neckDual_of_closes L T m bNew hb P,
    chordSupportDual_of_disjoint _ (hA bNew hb)⟩

/-- **The route-D endgame from the reduced residuals.** -/
theorem levelAnalytic3_of_reduced (hN : NeckClosing) (hP : ClosurePeriods)
    (hO : OldDualResidual) (hA : BNewAvoidsOld) : LevelAnalytic3 :=
  levelAnalytic3_of' hN hP stepExactLoops (fibreDualResidual'_of hO hA)

end ArithCoh.Jorgenson.Degeneration.TowerDualForms
