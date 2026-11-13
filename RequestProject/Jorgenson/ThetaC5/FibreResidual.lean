module

public import RequestProject.Jorgenson.ThetaC5.Residual
public import RequestProject.Jorgenson.ThetaC5.Torus
public import RequestProject.Jorgenson.ThetaC5.Fibre

/-!
# C5 on the route-D tower: the fibre residual and the torus `h⁰` discharged

* `spinPicNoSection_of_h0_eq_zero`: `SpinPicNoSection` holds trivially when `h⁰ = 0`;
* `FayPairDataEv.N₁_tendsto`, `FayPairDataEv.N₀_tendsto`: the Fay parameters tend to `0`;
* **`towerC5_hRF₁_of_hS`**, **`towerC5_hRF₀_of_hS`**: the fibre residual fields `hRF₁`, `hRF₀`
  of `TowerThetaResidual` from base `h⁰ = 0` alone. The fibre spin cocycle has `h⁰ = 0`
  eventually (`eventually_fibre_h0_eq_zero`: the uniform spin gap of the fibres, whose residual
  is base `h⁰ = 0`), so the implication "spin point off `W` ⇒ `h⁰ = 0`" holds;
* **`TowerThetaResidual2`**: what is left of C5 for the tower: the theta-nulls and `h⁰ = 0` of the
  two bases of each pair `n + 1` (the torus `h⁰` is `towerC5_torus_h0`, the fibre residual is
  `towerC5_hRF₁_of_hS`/`towerC5_hRF₀_of_hS`);
* `TowerThetaResidual2.toResidual : TowerThetaResidual2 → TowerThetaResidual`, and
  `TowerThetaResidual2.ofResidual` (so `TowerThetaResidual2` is exactly what remains).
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

section Pic

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [PreconnectedSpace M]
  {S : FiniteHolAtlas.{0} M} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- **`SpinPicNoSection` is trivial when `h⁰ = 0`.** -/
theorem spinPicNoSection_of_h0_eq_zero (p₀ : M) (m : ArithCoh.Theta.SymplecticMarking S κ)
    (hm : ArithCoh.Theta.GenusEqMarkingCard S m) (c : ArithCoh.Theta.LineCocycle S)
    (hc : ArithCoh.Theta.SpinData S c) (h : c.h0 = 0) : SpinPicNoSection m hm c hc :=
  ⟨p₀, fun _ _ _ => h⟩

end Pic

/-! ### The Fay parameters tend to `0` -/

theorem FayPairDataEv.N₁_tendsto {n : ℕ} {G : GeometricPairData n} (D : FayPairDataEv G) :
    Tendsto (fun m => (D.N₁.parameter m).value) atTop (𝓝 0) := by
  refine (G.pair.τ_tendsto.comp (tendsto_sub_atTop_nat D.k₁)).congr' ?_
  filter_upwards [eventually_ge_atTop D.k₁] with m hm
  simp only [Function.comp_apply]
  rw [← D.hτ₁ (m - D.k₁), Nat.sub_add_cancel hm]

theorem FayPairDataEv.N₀_tendsto {n : ℕ} {G : GeometricPairData n} (D : FayPairDataEv G) :
    Tendsto (fun m => (D.N₀.parameter m).value) atTop (𝓝 0) := by
  refine (G.pair.τ_tendsto.comp (tendsto_sub_atTop_nat D.k₀)).congr' ?_
  filter_upwards [eventually_ge_atTop D.k₀] with m hm
  simp only [Function.comp_apply]
  rw [← D.hτ₀ (m - D.k₀), Nat.sub_add_cancel hm]

/-! ### The fibre residual of the tower from base `h⁰ = 0` -/

/-- **The fibre residual `hRF₁`** of the tower from base `h⁰ = 0` (member 1). -/
theorem towerC5_hRF₁_of_hS
    (hS : ∀ n, CitedInputs.BaseSpinNoHarmonic (towerSupply7.geom n).pair.S₁
      (towerSupply7.geom n).pair.hcharts₁ (towerSupply7.geom n).pair.A₁
      (towerSupply7.geom n).pair.Q₁) :
    ∀ n, ∀ᶠ m in atTop, ∀ I : FibreMarkingInput (towerSupply7.geom n).pair.hcharts₁
      (towerSupply7.geom n).pair.he₁₁ (towerSupply7.geom n).pair.he₂₁ (towerFay7.fay n).N₁
      (towerFay7.fay n).P₁ (towerFay7.fay n).mB₁ m,
    ∀ hmI : ArithCoh.Theta.GenusEqMarkingCard _ I.marking,
    SpinPicNoSection I.marking hmI
      (spinCocycle (plumbingSpinAtlas (towerSupply7.geom n).pair.B₁
        ((towerFay7.fay n).N₁.parameter m)
        (towerSupply7.geom n).pair.S₁ (towerSupply7.geom n).pair.Q₁
        (towerSupply7.geom n).pair.e₁₁ (towerSupply7.geom n).pair.e₂₁
        (towerSupply7.geom n).pair.he₁₁ (towerSupply7.geom n).pair.he₂₁
        (towerSupply7.geom n).pair.hcharts₁))
      (spinData_spinCocycle (plumbingSpinAtlas (towerSupply7.geom n).pair.B₁
        ((towerFay7.fay n).N₁.parameter m)
        (towerSupply7.geom n).pair.S₁ (towerSupply7.geom n).pair.Q₁
        (towerSupply7.geom n).pair.e₁₁ (towerSupply7.geom n).pair.e₂₁
        (towerSupply7.geom n).pair.he₁₁ (towerSupply7.geom n).pair.he₂₁
        (towerSupply7.geom n).pair.hcharts₁)) := by
  intro n
  filter_upwards [eventually_fibre_h0_eq_zero (towerSupply7.geom n).pair.B₁
    (towerSupply7.geom n).pair.S₁ (towerSupply7.geom n).pair.hcharts₁
    (towerSupply7.geom n).pair.A₁ (towerSupply7.geom n).pair.Q₁
    (towerSupply7.geom n).pair.e₁₁ (towerSupply7.geom n).pair.e₂₁
    (towerSupply7.geom n).pair.he₁₁ (towerSupply7.geom n).pair.he₂₁ (hS n)
    (fun m => (towerFay7.fay n).N₁.parameter m) (FayPairDataEv.N₁_tendsto _)] with m hm I hmI
  exact spinPicNoSection_of_h0_eq_zero
    (neckInclusion _ _ ((towerFay7.fay n).N₁.parameter m).neck_nonempty.some) _ _ _ _ hm

/-- **The fibre residual `hRF₀`** of the tower from base `h⁰ = 0` (member 0). -/
theorem towerC5_hRF₀_of_hS
    (hS : ∀ n, CitedInputs.BaseSpinNoHarmonic (towerSupply7.geom n).pair.S₀
      (towerSupply7.geom n).pair.hcharts₀ (towerSupply7.geom n).pair.A₀
      (towerSupply7.geom n).pair.Q₀) :
    ∀ n, ∀ᶠ m in atTop, ∀ I : FibreMarkingInput (towerSupply7.geom n).pair.hcharts₀
      (towerSupply7.geom n).pair.he₁₀ (towerSupply7.geom n).pair.he₂₀ (towerFay7.fay n).N₀
      (towerFay7.fay n).P₀ (towerFay7.fay n).mB₀ m,
    ∀ hmI : ArithCoh.Theta.GenusEqMarkingCard _ I.marking,
    SpinPicNoSection I.marking hmI
      (spinCocycle (plumbingSpinAtlas (towerSupply7.geom n).pair.B₀
        ((towerFay7.fay n).N₀.parameter m)
        (towerSupply7.geom n).pair.S₀ (towerSupply7.geom n).pair.Q₀
        (towerSupply7.geom n).pair.e₁₀ (towerSupply7.geom n).pair.e₂₀
        (towerSupply7.geom n).pair.he₁₀ (towerSupply7.geom n).pair.he₂₀
        (towerSupply7.geom n).pair.hcharts₀))
      (spinData_spinCocycle (plumbingSpinAtlas (towerSupply7.geom n).pair.B₀
        ((towerFay7.fay n).N₀.parameter m)
        (towerSupply7.geom n).pair.S₀ (towerSupply7.geom n).pair.Q₀
        (towerSupply7.geom n).pair.e₁₀ (towerSupply7.geom n).pair.e₂₀
        (towerSupply7.geom n).pair.he₁₀ (towerSupply7.geom n).pair.he₂₀
        (towerSupply7.geom n).pair.hcharts₀)) := by
  intro n
  filter_upwards [eventually_fibre_h0_eq_zero (towerSupply7.geom n).pair.B₀
    (towerSupply7.geom n).pair.S₀ (towerSupply7.geom n).pair.hcharts₀
    (towerSupply7.geom n).pair.A₀ (towerSupply7.geom n).pair.Q₀
    (towerSupply7.geom n).pair.e₁₀ (towerSupply7.geom n).pair.e₂₀
    (towerSupply7.geom n).pair.he₁₀ (towerSupply7.geom n).pair.he₂₀ (hS n)
    (fun m => (towerFay7.fay n).N₀.parameter m) (FayPairDataEv.N₀_tendsto _)] with m hm I hmI
  exact spinPicNoSection_of_h0_eq_zero
    (neckInclusion _ _ ((towerFay7.fay n).N₀.parameter m).neck_nonempty.some) _ _ _ _ hm

/-! ### The remaining residual -/

/-- **The C5 residual of the route-D tower, second form**: the theta-nulls and `h⁰ = 0` of the
two bases of each pair `n + 1`. (The torus `h⁰` and the fibre residual are proved.) -/
structure TowerThetaResidual2 where
  /-- `θ(0, Ω) ≠ 0` on the genus-`n + 2` base of pair `n + 1`. -/
  thetaNull₁ : ∀ n, ArithCoh.Theta.riemannTheta
    (ArithCoh.Theta.periodMatrix (towerSupply7.geom (n + 1)).pair.S₁ (towerFay7.fay (n + 1)).mB₁)
    0 ≠ 0
  /-- `θ(0, Ω) ≠ 0` on the genus-`n + 1` base of pair `n + 1`. -/
  thetaNull₀ : ∀ n, ArithCoh.Theta.riemannTheta
    (ArithCoh.Theta.periodMatrix (towerSupply7.geom (n + 1)).pair.S₀ (towerFay7.fay (n + 1)).mB₀)
    0 ≠ 0
  /-- `h⁰ = 0` on the genus-`n + 2` base of pair `n + 1`. -/
  h0₁ : ∀ n, (spinCocycle (towerSupply7.geom (n + 1)).pair.Q₁).h0 = 0
  /-- `h⁰ = 0` on the genus-`n + 1` base of pair `n + 1`. -/
  h0₀ : ∀ n, (spinCocycle (towerSupply7.geom (n + 1)).pair.Q₀).h0 = 0

namespace TowerThetaResidual2

theorem hS₁ (R : TowerThetaResidual2) : ∀ n, CitedInputs.BaseSpinNoHarmonic
    (towerSupply7.geom n).pair.S₁ (towerSupply7.geom n).pair.hcharts₁
    (towerSupply7.geom n).pair.A₁ (towerSupply7.geom n).pair.Q₁
  | 0 => (baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mpr towerC5_torus_h0
  | n + 1 => (baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mpr (R.h0₁ n)

theorem hS₀ (R : TowerThetaResidual2) : ∀ n, CitedInputs.BaseSpinNoHarmonic
    (towerSupply7.geom n).pair.S₀ (towerSupply7.geom n).pair.hcharts₀
    (towerSupply7.geom n).pair.A₀ (towerSupply7.geom n).pair.Q₀
  | 0 => towerC5_hS₀_zero
  | n + 1 => (baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mpr (R.h0₀ n)

/-- **The residual of `TowerThetaResidual2`**: torus `h⁰` and fibre residual proved. -/
def toResidual (R : TowerThetaResidual2) : TowerThetaResidual where
  thetaNull₁ := R.thetaNull₁
  thetaNull₀ := R.thetaNull₀
  torus_h0 := towerC5_torus_h0
  h0₁ := R.h0₁
  h0₀ := R.h0₀
  hRF₁ := towerC5_hRF₁_of_hS R.hS₁
  hRF₀ := towerC5_hRF₀_of_hS R.hS₀

/-- Conversely (so `TowerThetaResidual2` is exactly what remains of `TowerThetaResidual`). -/
def ofResidual (R : TowerThetaResidual) : TowerThetaResidual2 where
  thetaNull₁ := R.thetaNull₁
  thetaNull₀ := R.thetaNull₀
  h0₁ := R.h0₁
  h0₀ := R.h0₀

/-- **The full C5 input of the tower** from `TowerThetaResidual2`. -/
def toCitedThetaEvV3 (R : TowerThetaResidual2) : CitedThetaEvV3 towerSupply7 towerFay7 :=
  R.toResidual.toCitedThetaEvV3

end TowerThetaResidual2

end ArithCoh.Jorgenson.ThetaC5
