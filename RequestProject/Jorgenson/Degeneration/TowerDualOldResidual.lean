module

public import RequestProject.Jorgenson.Degeneration.TowerDualOldFibreCup
public import RequestProject.Jorgenson.Degeneration.TowerDualOldGenus
public import RequestProject.Jorgenson.Degeneration.TowerDualOldAvoid
public import RequestProject.Jorgenson.Degeneration.TowerFay2GeomPeriods

/-!
# Route D: the residual (a) `OldDualResidual` proved, and the route-D endgame

For a level `L` with route-D data `T` (genus `card L.ι`, `towerFay3_genus`), the dual basis
`ζ_y = Re f_y` of the marking (`dualBasisOfMarking`) has potentials modulo `ℤ`
(`exists_modPotential`, Hodge input `towerFay3_hodge`); cutting them off the two unit disks
(`exists_disk_cut`: `ζ'_y = ζ_y + dφ_y` vanishes there, its potential is integral there) and
transferring to the fibre (`fibreForm`: `ζ'_y` on the exterior, `0` on the neck) gives:

* closed forms with the old periods `δ` (pushed loops: base periods; `dφ` has zero periods) and
  core period `0`;
* integral periods on all fibre loops (`chainPeriod_fibreForm_int`);
* cup matrix `stdCup` (`formWedge_fibreForm`, then `formWedge_add_exact`).

Hence **`oldDualResidual`**, **`fibreDualResidual'_proved`** and **`levelAnalytic3_proved`**.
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
  ArithCoh.Jorgenson.Degeneration.TowerDual ArithCoh.Jorgenson.Degeneration.TowerGlue

attribute [local instance] fiberChartedSpace

variable {g d : ℕ}

/-- `∫ (ζ x + dφ) ∧ (ζ y + dψ) = ∫ ζ x ∧ ζ y` for closed `ζ x, ζ y`. -/
theorem formWedge_addD_addD {M : Type} [TopologicalSpace M] [CompactSpace M] {S : FiniteHolAtlas M}
    (P : SmoothChartPartition S) {α β : SmoothRealForm S} (hα : α.IsClosedForm)
    (hβ : β.IsClosedForm) {φ ψ : M → ℝ} (hφ : ChartSmooth S φ) (hψ : ChartSmooth S ψ) :
    formWedge S P.toChartPartition (addD α φ hφ) (addD β ψ hψ) =
      formWedge S P.toChartPartition α β := by
  rw [formWedge_add_exact P α (addD α φ hφ) (addD β ψ hψ) (addD_isClosedForm hβ hψ) hφ
      (fun i z _ => rfl),
    formWedge_antisymm, formWedge_add_exact P β (addD β ψ hψ) α hα hψ (fun i z _ => rfl),
    ← formWedge_antisymm]

/-- **Residual (a), proved: `OldDualResidual`.** -/
theorem oldDualResidual : OldDualResidual := by
  intro g d L T
  refine Filter.Eventually.of_forall fun m bNew _ P => ?_
  haveI : Nonempty L.X := inferInstance
  have hH := towerFay3_hodge L T
  obtain ⟨Q⟩ := exists_smoothChartPartition L.S
  set D := dualBasisOfMarking T.mB T.exact (towerFay3_card L T) Q
  have hΦ : ∀ y, Nonempty (ModPotential (D.ζ y)) := fun y =>
    exists_modPotential hH (D.ζ y) (D.closed y) (D.integral y)
  have hcut := fun y => exists_disk_cut L.he₁ L.he₂ (D.closed y) ((hΦ y).some)
  choose φ hφ hvan hint using hcut
  set τ := stepParam L T.toTowerFay m
  have key : ∀ y (E : EmbeddedLoop (openAtlas L.S L.B.exterior L.B.exterior_nonempty)),
      (fibreForm L.hcharts L.hfirst L.hsecond (τ := τ) (addD (D.ζ y) (φ y) (hφ y))
        (hvan y)).chainPeriod (exteriorChartChain τ L.hcharts L.hfirst L.hsecond E.chain) =
        (D.ζ y).chainPeriod (toBaseLoop L.S L.B.exterior L.B.exterior_nonempty E).chain := by
    intro y E
    rw [chainPeriod_fibreForm_push]
    exact chainPeriod_addD (D.ζ y) (hφ y)
      (toBaseLoop L.S L.B.exterior L.B.exterior_nonempty E).toChartLoop
  refine ⟨{
    ω := fun y => fibreForm L.hcharts L.hfirst L.hsecond (τ := τ) (addD (D.ζ y) (φ y) (hφ y))
      (hvan y)
    closed := fun y => fibreForm_isClosedForm _ (addD_isClosedForm (D.closed y) (hφ y))
    old := fun x y => ?_
    core := fun y => chainPeriod_fibreForm_core _ _
    integral := fun y δ => chainPeriod_fibreForm_int (hvan y) (modAddD (hΦ y).some (hφ y))
      (hint y) δ
    cup := fun x y => ?_ }⟩
  · rw [← D.dual x y]
    rcases x with a | i
    · change _ = (D.ζ y).chainPeriod (T.mB.a a).chain
      rw [T.oldB.base_a a]
      exact key y (T.oldB.aE a)
    · change _ = (D.ζ y).chainPeriod (T.mB.b i).chain
      rw [T.oldB.base_b i]
      exact key y (T.oldB.bE i)
  · rw [formWedge_fibreForm P.toChartPartition Q.toChartPartition,
      formWedge_addD_addD Q (D.closed x) (D.closed y)]
    exact D.cup x y

/-- **`FibreDualResidual'`, proved.** -/
theorem fibreDualResidual'_proved : FibreDualResidual' :=
  fibreDualResidual'_of oldDualResidual bNewAvoidsOld

/-- **The route-D endgame: `LevelAnalytic3`, proved.** -/
theorem levelAnalytic3_proved : LevelAnalytic3 :=
  levelAnalytic3_of_reduced neckClosing closurePeriods oldDualResidual bNewAvoidsOld

end ArithCoh.Jorgenson.Degeneration.TowerDualForms
