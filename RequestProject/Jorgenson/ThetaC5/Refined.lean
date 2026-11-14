module

public import RequestProject.Jorgenson.Degeneration.TowerRefinedAssembly
public import RequestProject.Jorgenson.ThetaC5.FibreResidual
public import RequestProject.Jorgenson.Degeneration.TowerLowGenusAssembly

/-!
# C5 on the refined tower: `CitedThetaEvV3 (towerSupplyR' E) (towerFayR' E)`, proved

On the refined tower (`TowerRefinedAssembly`) every base is good: `θ(0, Ω) ≠ 0` and `h⁰ = 0`
(pair 0 as for `towerSupply7`; pair `n + 1` from `GoodLevel.good` of the level `n` and of the next
level). So every field of `CitedThetaEvV3` is proved:

* `hm₁, hm₀, hmF₁, hmF₀` (`towerFay3_genus`, `fib_genus`; pair 0 from `ThetaC5/Genus`);
* `hR₁, hR₀` (Riemann's theorem from the theta-nulls, `baseSpinPointOffW_of_theta_ne_zero`);
* `hS₁, hS₀` (`h⁰ = 0`);
* `hRF₁, hRF₀` (fibre `h⁰ = 0` from base `h⁰ = 0`, `hRF₁_of_hS`, `hRF₀_of_hS`, generic in the
  supply);
* `mP1, hmP1, p1_h0` (`ThetaC5/P1`).

* **`refinedThetaEvV3 E : CitedThetaEvV3 (towerSupplyR' E) (towerFayR' E)`**;
* **`lowGenusModelsR_refined E : LowGenusModelsR (towerSupplyR' E) (towerFayR' E)`** (pairs 0
  and 1 have the same bases as for `towerSupply3`).
-/

@[expose] public noncomputable section

open Set Filter Topology

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.ThetaC5

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.FibreMarking
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v3 ArithCoh.Jorgenson.ForwardJorgensonM0v7
open ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.ThetaRiemannBridge
open ArithCoh.Jorgenson.Degeneration.TowerRefined ArithCoh.Jorgenson.Degeneration.PairTower
open ArithCoh.Jorgenson.Degeneration.TowerFayFinal

/-! ### The fibre residual from base `h⁰ = 0`, for any supply -/

section Generic

variable (S : SupplyOfPairs) (F : FayBaseDataEv S)

/-- **The fibre residual `hRF₁`** from base `h⁰ = 0` (member 1), for any supply. -/
theorem hRF₁_of_hS
    (hS : ∀ n, CitedInputs.BaseSpinNoHarmonic (S.geom n).pair.S₁
      (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁ (S.geom n).pair.Q₁) :
    ∀ n, ∀ᶠ m in atTop, ∀ I : FibreMarkingInput (S.geom n).pair.hcharts₁
      (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (F.fay n).N₁ (F.fay n).P₁ (F.fay n).mB₁ m,
    ∀ hmI : ArithCoh.Theta.GenusEqMarkingCard _ I.marking,
    SpinPicNoSection I.marking hmI
      (spinCocycle (plumbingSpinAtlas (S.geom n).pair.B₁ ((F.fay n).N₁.parameter m)
        (S.geom n).pair.S₁ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁
        (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (S.geom n).pair.hcharts₁))
      (spinData_spinCocycle (plumbingSpinAtlas (S.geom n).pair.B₁ ((F.fay n).N₁.parameter m)
        (S.geom n).pair.S₁ (S.geom n).pair.Q₁ (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁
        (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (S.geom n).pair.hcharts₁)) := by
  intro n
  filter_upwards [eventually_fibre_h0_eq_zero (S.geom n).pair.B₁
    (S.geom n).pair.S₁ (S.geom n).pair.hcharts₁ (S.geom n).pair.A₁ (S.geom n).pair.Q₁
    (S.geom n).pair.e₁₁ (S.geom n).pair.e₂₁ (S.geom n).pair.he₁₁ (S.geom n).pair.he₂₁ (hS n)
    (fun m => (F.fay n).N₁.parameter m) (FayPairDataEv.N₁_tendsto _)] with m hm I hmI
  exact spinPicNoSection_of_h0_eq_zero
    (neckInclusion _ _ ((F.fay n).N₁.parameter m).neck_nonempty.some) _ _ _ _ hm

/-- **The fibre residual `hRF₀`** from base `h⁰ = 0` (member 0), for any supply. -/
theorem hRF₀_of_hS
    (hS : ∀ n, CitedInputs.BaseSpinNoHarmonic (S.geom n).pair.S₀
      (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀ (S.geom n).pair.Q₀) :
    ∀ n, ∀ᶠ m in atTop, ∀ I : FibreMarkingInput (S.geom n).pair.hcharts₀
      (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (F.fay n).N₀ (F.fay n).P₀ (F.fay n).mB₀ m,
    ∀ hmI : ArithCoh.Theta.GenusEqMarkingCard _ I.marking,
    SpinPicNoSection I.marking hmI
      (spinCocycle (plumbingSpinAtlas (S.geom n).pair.B₀ ((F.fay n).N₀.parameter m)
        (S.geom n).pair.S₀ (S.geom n).pair.Q₀ (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀
        (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (S.geom n).pair.hcharts₀))
      (spinData_spinCocycle (plumbingSpinAtlas (S.geom n).pair.B₀ ((F.fay n).N₀.parameter m)
        (S.geom n).pair.S₀ (S.geom n).pair.Q₀ (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀
        (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (S.geom n).pair.hcharts₀)) := by
  intro n
  filter_upwards [eventually_fibre_h0_eq_zero (S.geom n).pair.B₀
    (S.geom n).pair.S₀ (S.geom n).pair.hcharts₀ (S.geom n).pair.A₀ (S.geom n).pair.Q₀
    (S.geom n).pair.e₁₀ (S.geom n).pair.e₂₀ (S.geom n).pair.he₁₀ (S.geom n).pair.he₂₀ (hS n)
    (fun m => (F.fay n).N₀.parameter m) (FayPairDataEv.N₀_tendsto _)] with m hm I hmI
  exact spinPicNoSection_of_h0_eq_zero
    (neckInclusion _ _ ((F.fay n).N₀.parameter m).neck_nonempty.some) _ _ _ _ hm

end Generic

/-! ### The refined tower -/

variable (E : Extra)

/-- The good level of member 0 of pair `n + 1`. -/
abbrev glvl (n : ℕ) : GoodLevel (1 + n) 1 := syncLevelR E n 1

theorem refined_hm₁ (n : ℕ) : ArithCoh.Theta.GenusEqMarkingCard ((towerSupplyR' E).geom n).pair.S₁
    ((towerFayR' E).fay n).mB₁ := by
  cases n with
  | zero => exact PairZero.syncGenus₁ PairZero.pairZeroN₀
  | succ n => exact TowerDualForms.towerFay3_genus ((glvl E n).next E).F.L ((glvl E n).next E).F.T

theorem refined_hm₀ (n : ℕ) : ArithCoh.Theta.GenusEqMarkingCard ((towerSupplyR' E).geom n).pair.S₀
    ((towerFayR' E).fay n).mB₀ := by
  cases n with
  | zero => exact PairZero.syncGenus₀ PairZero.pairZeroN₀
  | succ n => exact TowerDualForms.towerFay3_genus (glvl E n).F.L (glvl E n).F.T

theorem refined_hR₁ : ∀ n, BaseSpinPointOffW ((towerFayR' E).fay n).mB₁ (refined_hm₁ E n)
    (spinCocycle ((towerSupplyR' E).geom n).pair.Q₁)
    (spinData_spinCocycle ((towerSupplyR' E).geom n).pair.Q₁)
  | 0 => towerC5_hR₁_zero
  | n + 1 => baseSpinPointOffW_of_theta_ne_zero _ _ _ _ ((glvl E n).next E).F.T.hε
      ((glvl E n).next E).good.1

theorem refined_hR₀ : ∀ n, BaseSpinPointOffW ((towerFayR' E).fay n).mB₀ (refined_hm₀ E n)
    (spinCocycle ((towerSupplyR' E).geom n).pair.Q₀)
    (spinData_spinCocycle ((towerSupplyR' E).geom n).pair.Q₀)
  | 0 => towerC5_hR₀_zero
  | n + 1 => baseSpinPointOffW_of_theta_ne_zero _ _ _ _ (glvl E n).F.T.hε (glvl E n).good.1

theorem refined_hS₁ : ∀ n, CitedInputs.BaseSpinNoHarmonic ((towerSupplyR' E).geom n).pair.S₁
    ((towerSupplyR' E).geom n).pair.hcharts₁ ((towerSupplyR' E).geom n).pair.A₁
    ((towerSupplyR' E).geom n).pair.Q₁
  | 0 => (baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mpr towerC5_torus_h0
  | n + 1 => (baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mpr ((glvl E n).next E).good.2

theorem refined_hS₀ : ∀ n, CitedInputs.BaseSpinNoHarmonic ((towerSupplyR' E).geom n).pair.S₀
    ((towerSupplyR' E).geom n).pair.hcharts₀ ((towerSupplyR' E).geom n).pair.A₀
    ((towerSupplyR' E).geom n).pair.Q₀
  | 0 => towerC5_hS₀_zero
  | n + 1 => (baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mpr (glvl E n).good.2

theorem refined_hmF₁_all (n m : ℕ) (I : FibreMarkingInput ((towerSupplyR' E).geom n).pair.hcharts₁
      ((towerSupplyR' E).geom n).pair.he₁₁ ((towerSupplyR' E).geom n).pair.he₂₁
      ((towerFayR' E).fay n).N₁ ((towerFayR' E).fay n).P₁ ((towerFayR' E).fay n).mB₁ m) :
    ArithCoh.Theta.GenusEqMarkingCard _ I.marking := by
  cases n with
  | zero => exact towerC5_hmF₁_all 0 m I
  | succ n =>
    exact TowerFay2Analytic.fib_genus ((glvl E n).next E).F.L.hcharts
      ((glvl E n).next E).F.L.he₁ ((glvl E n).next E).F.L.he₂ _
      ((glvl E n).next E).F.T.base.F m

theorem refined_hmF₀_all (n m : ℕ) (I : FibreMarkingInput ((towerSupplyR' E).geom n).pair.hcharts₀
      ((towerSupplyR' E).geom n).pair.he₁₀ ((towerSupplyR' E).geom n).pair.he₂₀
      ((towerFayR' E).fay n).N₀ ((towerFayR' E).fay n).P₀ ((towerFayR' E).fay n).mB₀ m) :
    ArithCoh.Theta.GenusEqMarkingCard _ I.marking := by
  cases n with
  | zero => exact towerC5_hmF₀_all 0 m I
  | succ n =>
    exact TowerFay2Analytic.fib_genus (glvl E n).F.L.hcharts (glvl E n).F.L.he₁
      (glvl E n).F.L.he₂ _ (glvl E n).F.T.base.F m

/-- **C5 on the refined tower, proved** (all fields of `CitedThetaEvV3`). -/
def refinedThetaEvV3 : CitedThetaEvV3 (towerSupplyR' E) (towerFayR' E) where
  hm₁ := refined_hm₁ E
  hm₀ := refined_hm₀ E
  hR₁ := refined_hR₁ E
  hR₀ := refined_hR₀ E
  hS₁ := refined_hS₁ E
  hS₀ := refined_hS₀ E
  hmF₁ n := Eventually.of_forall fun m I => refined_hmF₁_all E n m I
  hmF₀ n := Eventually.of_forall fun m I => refined_hmF₀_all E n m I
  hRF₁ := hRF₁_of_hS _ _ (refined_hS₁ E)
  hRF₀ := hRF₀_of_hS _ _ (refined_hS₀ E)
  mP1 := p1EmptyMarking
  hmP1 := p1_hm
  p1_h0 := p1Spin_h0

/-! ### The low-genus models of the refined tower -/

open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus ArithCoh.Jorgenson.Degeneration.FayBaseTate
open ArithCoh.Jorgenson.Degeneration.TowerLowGenus ArithCoh.Jorgenson.Degeneration.TowerFay2
open ArithCoh.Jorgenson.ForwardElliptic (originalEllipticTau)

/-- The genus-1 base of pair 1 of the refined tower is a `TorusRModel` (as for `towerSupply3`). -/
theorem refined_pairOne_base₀_torusRModel :
    TorusRModel (((towerSupplyR' E).geom 1).pair.base₀
      ((towerFayR' E).fay 1).N₀ ((towerFayR' E).fay 1).P₀) := by
  refine ⟨towerB 1, towerB_pos 1, 1, .diagonal, true, true, _, Unit, inferInstance,
    inferInstance, ((towerFayR' E).fay 1).P₀.oldPeriodMatrix, 0, 0, rfl, rfl, rfl, ?_⟩
  have hΩ : ((towerFayR' E).fay 1).P₀.oldPeriodMatrix = Ωt (towerB 1) :=
    ((towerFayR' E).fay 1).hΩ₀.trans
      (towerTorusMarkingQ_periodMatrix (towerB 1) (towerB_pos 1) 1)
  rw [hΩ]
  have h1 : (Ωt (towerB 1) : Matrix Unit Unit ℂ) =
      fun _ _ : Unit => originalEllipticTau 0 (towerB 1) := by
    funext i j
    simp [Ωt, originalEllipticTau]
  rw [h1]
  rfl

/-- **The low-genus input of the refined tower.** -/
def lowGenusModelsR_refined : LowGenusModelsR (towerSupplyR' E) (towerFayR' E) where
  tate21F₀ := towerSupply3_hF₀ liftBilinearMarkedR_proved
  tate21B₁ := pairZero_base₁_genusOneModel'
  tate32B₀ := Or.inr (refined_pairOne_base₀_torusRModel E)
  p1B₀ := pairZero_base₀_p1ModelOnTargets _ _

end ArithCoh.Jorgenson.ThetaC5
