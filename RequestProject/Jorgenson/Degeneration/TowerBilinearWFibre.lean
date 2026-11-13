module

public import RequestProject.Jorgenson.Degeneration.TowerBilinearW
public import RequestProject.Jorgenson.Degeneration.TowerFayFinalStep

/-!
# The smooth bilinear relation (W) on the tower fibre

Specialization of `TowerBilinearW.formWedge_eq_marking_periods` to the setting of
`TowerFayFinal.LiftBilinearMarkedR`: a symplectic marking `mF` of the `m`-th fibre `stepFib L T m`
(indexed by `L.ι ⊕ Unit`) on a fibre with the Hodge input `hH` (one of the hypotheses of
`LiftBilinearMarkedR`). This is piece (3) of route D §5 (`TOWER_INTERSECTION_DESIGN.md`):

* `fibre_bilinearW`: `∫ σ ∧ τ = Σ_x (A_x σ · B_x τ − B_x σ · A_x τ)` for closed `C^∞` forms;
* `fibre_bilinearW_normalized`: for `σ` with zero `mF`-A-periods and an A-normalized holomorphic
  `f` (`A_x f = δ_xj`): `∫ σ ∧ Re f = −B_j σ` and `∫ σ ∧ Re (i f) = 0` (the uses in §5 step 3).
-/

@[expose] public noncomputable section

open Set Complex

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.Degeneration.TowerBilinearW

open ArithCoh.Theta ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
  ArithCoh.Jorgenson.Degeneration.PairTower ArithCoh.Jorgenson.Degeneration.TowerFay2

attribute [local instance] fiberChartedSpace

variable {g d : ℕ}

/-- **(W) on the fibre** for a marking `mF` of `stepFib L T m` (as in `LiftBilinearMarkedR`). -/
theorem fibre_bilinearW (L : TowerLevel g d) (T : TowerFay L) (m : ℕ)
    (mF : SymplecticMarking (stepFib L T m) (L.ι ⊕ Unit))
    (hH : HodgeDecompositionExistsSmooth (stepFib L T m))
    (P : SmoothChartPartition (stepFib L T m)) (σ τ : SmoothRealForm (stepFib L T m))
    (hσ : σ.IsClosedForm) (hτ : τ.IsClosedForm) :
    formWedge (stepFib L T m) P.toChartPartition σ τ =
      ∑ x, (σ.chainPeriod (mF.a x).chain * τ.chainPeriod (mF.b x).chain -
        σ.chainPeriod (mF.b x).chain * τ.chainPeriod (mF.a x).chain) :=
  formWedge_eq_marking_periods hH mF P σ τ hσ hτ

/-- **(W) on the fibre against an A-normalized holomorphic form** (§5 step 3). -/
theorem fibre_bilinearW_normalized (L : TowerLevel g d) (T : TowerFay L) (m : ℕ)
    (mF : SymplecticMarking (stepFib L T m) (L.ι ⊕ Unit))
    (hH : HodgeDecompositionExistsSmooth (stepFib L T m))
    (P : SmoothChartPartition (stepFib L T m)) (σ : SmoothRealForm (stepFib L T m))
    (hσ : σ.IsClosedForm) (hA : ∀ x, σ.chainPeriod (mF.a x).chain = 0)
    (f : holForms (stepFib L T m)) (j : L.ι ⊕ Unit)
    (hf : ∀ x, mF.A x f = if x = j then 1 else 0) :
    formWedge (stepFib L T m) P.toChartPartition σ (realPartForm f).toSmooth =
        -σ.chainPeriod (mF.b j).chain ∧
      formWedge (stepFib L T m) P.toChartPartition σ (realPartForm (I • f)).toSmooth = 0 := by
  classical
  exact formWedge_normalized hH mF P σ hσ hA f j hf

/-- Smooth chart partitions of the fibre exist, so (W) can be applied on it. -/
theorem fibre_exists_smoothChartPartition (L : TowerLevel g d) (T : TowerFay L) (m : ℕ) :
    Nonempty (SmoothChartPartition (stepFib L T m)) :=
  exists_smoothChartPartition _

end ArithCoh.Jorgenson.Degeneration.TowerBilinearW
