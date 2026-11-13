module

public import RequestProject.Jorgenson.Degeneration.TowerDualFormsNeck
public import RequestProject.Jorgenson.Degeneration.TowerDualLevel
public import RequestProject.Jorgenson.Degeneration.TowerGlueTower

/-!
# Route D at a tower level: the neck family `NeckDual` (part (b) of `FibreDualResidual'`)

**`neckDual_of_closes`**: for every level `L`, `T : TowerFay3 L`, `m`, every neck closure `bNew`
of the base arc and every smooth chart partition `P` of the fibre, the neck form
`neckForm` (`η = dλ(|z|)`) is a `NeckDual P (codexLoops L T m bNew)`:
zero periods on the pushed old loops, period `1` on `bNew`, integral periods and
`∫ β ∧ η = ∫_core β` (no `m`-largeness needed). Hence **`eventually_neckDual`**.
-/

@[expose] public noncomputable section

open Set Filter

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerDualForms

open ArithCoh.Theta ArithCoh.Jorgenson.Surface
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.FibreMarking ArithCoh.Jorgenson.Degeneration.PairTower
  ArithCoh.Jorgenson.Degeneration.TowerFay2 ArithCoh.Jorgenson.Degeneration.TowerFay3
  ArithCoh.Jorgenson.Degeneration.TowerGlue ArithCoh.Jorgenson.Degeneration.TowerDual

attribute [local instance] fiberChartedSpace

variable {g d : ℕ}

/-- **The neck family at a tower level** (N4/N9): the neck form is a `NeckDual` for Codex's loops
of every neck closure `bNew` and every smooth partition. -/
def neckDualOfCloses (L : TowerLevel g d) (T : TowerFay3 L) (m : ℕ)
    (bNew : EmbeddedLoop (stepFib L T.toTowerFay m))
    (hb : Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) bNew)
    (P : SmoothChartPartition (stepFib L T.toTowerFay m)) :
    NeckDual P (codexLoops L T.toTowerFay2 m bNew) where
  η := neckForm L.S L.B (stepParam L T.toTowerFay m) L.hcharts L.hfirst L.hsecond
  closed := neckForm_isClosedForm
  old x := by
    rcases x with a | i
    · exact neckForm_exterior (T.oldB.aE a).chain
    · exact neckForm_exterior (T.oldB.bE i).chain
  bnew := neckForm_newLoop bNew.toChartLoop
    (isNewLoop_of_closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m)
      bNew hb)
  integral δ := neckForm_chainPeriod_mem δ
  pd β hβ := neckForm_pd P β hβ

theorem neckDual_of_closes (L : TowerLevel g d) (T : TowerFay3 L) (m : ℕ)
    (bNew : EmbeddedLoop (stepFib L T.toTowerFay m))
    (hb : Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) bNew)
    (P : SmoothChartPartition (stepFib L T.toTowerFay m)) :
    Nonempty (NeckDual P (codexLoops L T.toTowerFay2 m bNew)) :=
  ⟨neckDualOfCloses L T m bNew hb P⟩

/-- **Part (b) of the residual, in its eventual form.** -/
theorem eventually_neckDual (L : TowerLevel g d) (T : TowerFay3 L) :
    ∀ᶠ m in atTop, ∀ bNew : EmbeddedLoop (stepFib L T.toTowerFay m),
      Closes L.hcharts L.he₁ L.he₂ T.arcs.arcB.toArcGeom (T.base.N.parameter m) bNew →
      ∀ P : SmoothChartPartition (stepFib L T.toTowerFay m),
        Nonempty (NeckDual P (codexLoops L T.toTowerFay2 m bNew)) :=
  Eventually.of_forall fun m bNew hb P => neckDual_of_closes L T m bNew hb P

end ArithCoh.Jorgenson.Degeneration.TowerDualForms
