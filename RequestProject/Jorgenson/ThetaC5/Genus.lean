module

public import RequestProject.Jorgenson.ForwardJorgensonM0v7
public import RequestProject.Jorgenson.Degeneration.TowerDualOldGenus
public import RequestProject.Jorgenson.Degeneration.TowerFay2Analytic
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking0AnalyticForms
public import RequestProject.Jorgenson.Degeneration.PairZeroFibreMarking1AnalyticReduction

/-!
# C5 on the route-D tower: the genus fields `hm₁, hm₀, hmF₁, hmF₀`

For the unconditional tower supply `towerSupply7` with its Fay data `towerFay7`:

* `tFib_genus`: the Tate fibre `tFib τ` (plumbed `P¹`) has genus `1` (every form is `c • dζ`,
  `tFib_holForm_eq_smul`, and `dζ ≠ 0`);
* **`towerC5_hm₁`, `towerC5_hm₀`**: `GenusEqMarkingCard` of both base markings of every pair
  (pair 0: `syncGenus₁`, `syncGenus₀`; pair `n + 1`: `towerFay3_genus` of the two levels);
* **`towerC5_hmF₁`, `towerC5_hmF₀`**: for *every* `m` and every fibre marking input,
  `GenusEqMarkingCard` of the fibre marking (pair `n + 1` and pair 0 member 1: `fib_genus` with
  the first-kind basis of the base seed data; pair 0 member 0: `tFib_genus`).
-/

@[expose] public noncomputable section

open Set Filter Topology

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.ThetaC5

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v7
open ArithCoh.Jorgenson.Degeneration.TowerFayFinal ArithCoh.Jorgenson.Degeneration.PairTower
open ArithCoh.Jorgenson.Degeneration.FibreMarking

/-! ### The Tate fibre has genus one -/

/-- `dζ ≠ 0` on the Tate fibre. -/
theorem tDZ_ne_zero (τ : Parameter) : PairZero.tDZ τ ≠ 0 := by
  intro h
  obtain ⟨a, ha⟩ := (PairZero.tFib τ).cover
    ((TatePlumbing.tateHomeomorph τ).symm (TatePlumbing.torusProj τ 0))
  have hz := ((PairZero.tFib τ).chart a).map_source ha
  have h1 := PairZero.tDZ_apply τ hz
  rw [h] at h1
  exact PairZero.tDZCoeff_ne_zero τ a hz h1.symm

/-- **The Tate fibre (plumbed `P¹`) has genus `1`.** -/
theorem tFib_genus (τ : Parameter) : ArithCoh.Theta.genus (PairZero.tFib τ) = 1 := by
  rw [ArithCoh.Theta.genus_eq_finrank]
  rw [finrank_eq_one_iff_of_nonzero' (PairZero.tDZ τ) (tDZ_ne_zero τ)]
  intro w
  exact ⟨PairZero.tFormConst τ w, (PairZero.tFib_holForm_eq_smul τ w).symm⟩

/-! ### The base genus fields -/

/-- The route-D level of member 0 of pair `n + 1`. -/
abbrev lvl (n : ℕ) : TowerFay3.FayLevel3 (1 + n) 1 := syncLevel3R liftBilinearMarkedR_proved n 1

/-- **`hm₁`** for the tower. -/
theorem towerC5_hm₁ (n : ℕ) :
    ArithCoh.Theta.GenusEqMarkingCard (towerSupply7.geom n).pair.S₁ (towerFay7.fay n).mB₁ := by
  cases n with
  | zero => exact PairZero.syncGenus₁ PairZero.pairZeroN₀
  | succ n =>
    exact TowerDualForms.towerFay3_genus (FayLevel3.nextR liftBilinearMarkedR_proved (lvl n)).L
      (FayLevel3.nextR liftBilinearMarkedR_proved (lvl n)).T

/-- **`hm₀`** for the tower. -/
theorem towerC5_hm₀ (n : ℕ) :
    ArithCoh.Theta.GenusEqMarkingCard (towerSupply7.geom n).pair.S₀ (towerFay7.fay n).mB₀ := by
  cases n with
  | zero => exact PairZero.syncGenus₀ PairZero.pairZeroN₀
  | succ n => exact TowerDualForms.towerFay3_genus (lvl n).L (lvl n).T

/-! ### The fibre genus fields (at every index) -/

/-- **`hmF₁`** for the tower, at every index. -/
theorem towerC5_hmF₁_all (n m : ℕ) (I : FibreMarkingInput (towerSupply7.geom n).pair.hcharts₁
      (towerSupply7.geom n).pair.he₁₁ (towerSupply7.geom n).pair.he₂₁ (towerFay7.fay n).N₁
      (towerFay7.fay n).P₁ (towerFay7.fay n).mB₁ m) :
    ArithCoh.Theta.GenusEqMarkingCard _ I.marking := by
  cases n with
  | zero =>
    exact TowerFay2Analytic.fib_genus (towerSupply7.geom 0).pair.hcharts₁
      (towerSupply7.geom 0).pair.he₁₁ (towerSupply7.geom 0).pair.he₂₁ (towerFay7.fay 0).N₁
      PairZero.pz1F m
  | succ n =>
    exact TowerFay2Analytic.fib_genus
      (FayLevel3.nextR liftBilinearMarkedR_proved (lvl n)).L.hcharts
      (FayLevel3.nextR liftBilinearMarkedR_proved (lvl n)).L.he₁
      (FayLevel3.nextR liftBilinearMarkedR_proved (lvl n)).L.he₂ _
      (FayLevel3.nextR liftBilinearMarkedR_proved (lvl n)).T.base.F m

/-- **`hmF₀`** for the tower, at every index. -/
theorem towerC5_hmF₀_all (n m : ℕ) (I : FibreMarkingInput (towerSupply7.geom n).pair.hcharts₀
      (towerSupply7.geom n).pair.he₁₀ (towerSupply7.geom n).pair.he₂₀ (towerFay7.fay n).N₀
      (towerFay7.fay n).P₀ (towerFay7.fay n).mB₀ m) :
    ArithCoh.Theta.GenusEqMarkingCard _ I.marking := by
  cases n with
  | zero =>
    change ArithCoh.Theta.genus (PairZero.tFib (PairZero.pairZeroN₀.parameter m)) =
      Fintype.card (Empty ⊕ Unit)
    rw [tFib_genus]
    rfl
  | succ n =>
    exact TowerFay2Analytic.fib_genus (lvl n).L.hcharts (lvl n).L.he₁ (lvl n).L.he₂ _
      (lvl n).T.base.F m

theorem towerC5_hmF₁ (n : ℕ) : ∀ᶠ m in atTop, ∀ I : FibreMarkingInput
      (towerSupply7.geom n).pair.hcharts₁ (towerSupply7.geom n).pair.he₁₁
      (towerSupply7.geom n).pair.he₂₁ (towerFay7.fay n).N₁ (towerFay7.fay n).P₁
      (towerFay7.fay n).mB₁ m,
    ArithCoh.Theta.GenusEqMarkingCard _ I.marking :=
  Eventually.of_forall fun m I => towerC5_hmF₁_all n m I

theorem towerC5_hmF₀ (n : ℕ) : ∀ᶠ m in atTop, ∀ I : FibreMarkingInput
      (towerSupply7.geom n).pair.hcharts₀ (towerSupply7.geom n).pair.he₁₀
      (towerSupply7.geom n).pair.he₂₀ (towerFay7.fay n).N₀ (towerFay7.fay n).P₀
      (towerFay7.fay n).mB₀ m,
    ArithCoh.Theta.GenusEqMarkingCard _ I.marking :=
  Eventually.of_forall fun m I => towerC5_hmF₀_all n m I

end ArithCoh.Jorgenson.ThetaC5
