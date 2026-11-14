module

public import RequestProject.Jorgenson.ThetaC5.Genus
public import RequestProject.Jorgenson.ThetaC5.P1
public import RequestProject.Jorgenson.ThetaC5.ThetaNull

/-!
# C5 on the route-D tower: the residual and `CitedThetaEvV3 towerSupply7 towerFay7`

Proved for the tower (files `Genus`, `P1`, `ThetaNull`): `hm₁, hm₀, hmF₁, hmF₀` (all pairs,
all indices), `mP1, hmP1, p1_h0`, `hR₀ 0`, `hS₀ 0` (the `P¹` base of pair 0), `hR₁ 0` (the torus
base of pair 0, `θ(0, i) > 0`). What is left is **`TowerThetaResidual`**:

* `thetaNull₁ n`, `thetaNull₀ n`: `θ(0, Ω) ≠ 0` for the two bases of pair `n + 1` (they give
  `hR₁ (n+1)`, `hR₀ (n+1)` by Riemann's theorem, `baseSpinPointOffW_of_theta_ne_zero`);
* `torus_h0`: `h⁰ = 0` for the even spin structure of the torus base of pair 0;
* `h0₁ n`, `h0₀ n`: `h⁰ = 0` for the spin structures of the two bases of pair `n + 1`;
* `hRF₁, hRF₀`: the fibre residual `SpinPicNoSection` (eventually, as in `CitedThetaEvV3`).

`TowerThetaResidual.toCitedThetaEvV3` assembles the full C5 input.

**The Abel form** `TowerThetaAbel`: the `h⁰` fields replaced by the theta-free
`SpinPicNoSection` on the bases (the same statement as the fibre residual `hRF`), so that C5 for
the tower is: the theta-nulls of the bases of pairs `n + 1`, and "spin point off `W_{g−1}` ⇒
`h⁰ = 0`" (spin ↔ `Pic_{g−1}` plus Abel) on every tower surface
(`TowerThetaAbel.toResidual`).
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

/-- **The C5 residual of the route-D tower.** -/
structure TowerThetaResidual where
  /-- `θ(0, Ω) ≠ 0` on the genus-`n + 2` base of pair `n + 1`. -/
  thetaNull₁ : ∀ n, ArithCoh.Theta.riemannTheta
    (ArithCoh.Theta.periodMatrix (towerSupply7.geom (n + 1)).pair.S₁ (towerFay7.fay (n + 1)).mB₁)
    0 ≠ 0
  /-- `θ(0, Ω) ≠ 0` on the genus-`n + 1` base of pair `n + 1`. -/
  thetaNull₀ : ∀ n, ArithCoh.Theta.riemannTheta
    (ArithCoh.Theta.periodMatrix (towerSupply7.geom (n + 1)).pair.S₀ (towerFay7.fay (n + 1)).mB₀)
    0 ≠ 0
  /-- `h⁰ = 0` for the even spin structure of the torus base of pair 0. -/
  torus_h0 : (spinCocycle (towerSupply7.geom 0).pair.Q₁).h0 = 0
  /-- `h⁰ = 0` on the genus-`n + 2` base of pair `n + 1`. -/
  h0₁ : ∀ n, (spinCocycle (towerSupply7.geom (n + 1)).pair.Q₁).h0 = 0
  /-- `h⁰ = 0` on the genus-`n + 1` base of pair `n + 1`. -/
  h0₀ : ∀ n, (spinCocycle (towerSupply7.geom (n + 1)).pair.Q₀).h0 = 0
  /-- The fibre residual (member 1), as in `CitedThetaEvV3`. -/
  hRF₁ : ∀ n, ∀ᶠ m in atTop, ∀ I : FibreMarkingInput (towerSupply7.geom n).pair.hcharts₁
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
        (towerSupply7.geom n).pair.hcharts₁))
  /-- The fibre residual (member 0), as in `CitedThetaEvV3`. -/
  hRF₀ : ∀ n, ∀ᶠ m in atTop, ∀ I : FibreMarkingInput (towerSupply7.geom n).pair.hcharts₀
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
        (towerSupply7.geom n).pair.hcharts₀))

namespace TowerThetaResidual

theorem hR₁ (R : TowerThetaResidual) : ∀ n, BaseSpinPointOffW (towerFay7.fay n).mB₁ (towerC5_hm₁ n)
    (spinCocycle (towerSupply7.geom n).pair.Q₁) (spinData_spinCocycle (towerSupply7.geom n).pair.Q₁)
  | 0 => towerC5_hR₁_zero
  | n + 1 => baseSpinPointOffW_of_theta_ne_zero _ _ _ _ (towerFay7_hε₁ (n + 1)) (R.thetaNull₁ n)

theorem hR₀ (R : TowerThetaResidual) : ∀ n, BaseSpinPointOffW (towerFay7.fay n).mB₀ (towerC5_hm₀ n)
    (spinCocycle (towerSupply7.geom n).pair.Q₀) (spinData_spinCocycle (towerSupply7.geom n).pair.Q₀)
  | 0 => towerC5_hR₀_zero
  | n + 1 => baseSpinPointOffW_of_theta_ne_zero _ _ _ _ (towerFay7_hε₀ (n + 1)) (R.thetaNull₀ n)

theorem hS₁ (R : TowerThetaResidual) : ∀ n, CitedInputs.BaseSpinNoHarmonic (towerSupply7.geom n).pair.S₁
    (towerSupply7.geom n).pair.hcharts₁ (towerSupply7.geom n).pair.A₁ (towerSupply7.geom n).pair.Q₁
  | 0 => (baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mpr R.torus_h0
  | n + 1 => (baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mpr (R.h0₁ n)

theorem hS₀ (R : TowerThetaResidual) : ∀ n, CitedInputs.BaseSpinNoHarmonic (towerSupply7.geom n).pair.S₀
    (towerSupply7.geom n).pair.hcharts₀ (towerSupply7.geom n).pair.A₀ (towerSupply7.geom n).pair.Q₀
  | 0 => towerC5_hS₀_zero
  | n + 1 => (baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mpr (R.h0₀ n)

/-- **The full C5 input of the tower** from its residual. -/
def toCitedThetaEvV3 (R : TowerThetaResidual) : CitedThetaEvV3 towerSupply7 towerFay7 where
  hm₁ := towerC5_hm₁
  hm₀ := towerC5_hm₀
  hR₁ := R.hR₁
  hR₀ := R.hR₀
  hS₁ := R.hS₁
  hS₀ := R.hS₀
  hmF₁ := towerC5_hmF₁
  hmF₀ := towerC5_hmF₀
  hRF₁ := R.hRF₁
  hRF₀ := R.hRF₀
  mP1 := p1EmptyMarking
  hmP1 := p1_hm
  p1_h0 := p1Spin_h0

end TowerThetaResidual

/-- **Conversely**, the residual follows from `CitedThetaEvV3` (so it is exactly what remains). -/
def TowerThetaResidual.ofCitedThetaEvV3 (T : CitedThetaEvV3 towerSupply7 towerFay7) :
    TowerThetaResidual where
  thetaNull₁ n := theta_ne_zero_of_baseSpinPointOffW _ (T.hm₁ (n + 1)) _ _ (towerFay7_hε₁ (n + 1))
    (by rw [T.hm₁ (n + 1), (towerSupply7.geom (n + 1)).card₁]; omega) (T.hR₁ (n + 1))
  thetaNull₀ n := theta_ne_zero_of_baseSpinPointOffW _ (T.hm₀ (n + 1)) _ _ (towerFay7_hε₀ (n + 1))
    (by rw [T.hm₀ (n + 1), (towerSupply7.geom (n + 1)).card₀]; omega) (T.hR₀ (n + 1))
  torus_h0 := (baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mp (T.hS₁ 0)
  h0₁ n := (baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mp (T.hS₁ (n + 1))
  h0₀ n := (baseSpinNoHarmonic_iff_h0_eq_zero _ _ _ _).mp (T.hS₀ (n + 1))
  hRF₁ := T.hRF₁
  hRF₀ := T.hRF₀

/-! ### The Abel form -/

section Abel

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [PreconnectedSpace M]
  {S : FiniteHolAtlas.{0} M} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- `h⁰ = 0` from the theta-null and the theta-free residual `SpinPicNoSection`
(spin characteristic `0`, positive genus). -/
theorem h0_eq_zero_of_spinPicNoSection (m : ArithCoh.Theta.SymplecticMarking S κ)
    (hm : ArithCoh.Theta.GenusEqMarkingCard S m) (hg : 0 < ArithCoh.Theta.genus S)
    (c : ArithCoh.Theta.LineCocycle S) (hc : ArithCoh.Theta.SpinData S c)
    (h0 : ArithCoh.Theta.IsSpinCharacteristic S m c hc 0)
    (hθ : ArithCoh.Theta.riemannTheta (ArithCoh.Theta.periodMatrix S m) 0 ≠ 0)
    (hP : SpinPicNoSection m hm c hc) : c.h0 = 0 := by
  obtain ⟨p₀, hp⟩ := hP
  refine hp 0 h0 ((theta_ne_zero_iff_not_spinPointOnW m hm p₀ hg 0).mp ?_)
  rw [ArithCoh.Theta.HalfChar.theta_zero]
  exact hθ

end Abel

/-- **The C5 residual of the tower in Abel form**: theta-nulls of the bases of pairs `n + 1`, and
the theta-free `SpinPicNoSection` (spin point off `W_{g−1} + κ₀` ⇒ `h⁰ = 0`) on every base and,
eventually, on every fibre. -/
structure TowerThetaAbel where
  thetaNull₁ : ∀ n, ArithCoh.Theta.riemannTheta
    (ArithCoh.Theta.periodMatrix (towerSupply7.geom (n + 1)).pair.S₁ (towerFay7.fay (n + 1)).mB₁)
    0 ≠ 0
  thetaNull₀ : ∀ n, ArithCoh.Theta.riemannTheta
    (ArithCoh.Theta.periodMatrix (towerSupply7.geom (n + 1)).pair.S₀ (towerFay7.fay (n + 1)).mB₀)
    0 ≠ 0
  pic₁ : ∀ n, SpinPicNoSection (towerFay7.fay n).mB₁ (towerC5_hm₁ n)
    (spinCocycle (towerSupply7.geom n).pair.Q₁) (spinData_spinCocycle (towerSupply7.geom n).pair.Q₁)
  pic₀ : ∀ n, SpinPicNoSection (towerFay7.fay (n + 1)).mB₀ (towerC5_hm₀ (n + 1))
    (spinCocycle (towerSupply7.geom (n + 1)).pair.Q₀)
    (spinData_spinCocycle (towerSupply7.geom (n + 1)).pair.Q₀)
  hRF₁ : ∀ n, ∀ᶠ m in atTop, ∀ I : FibreMarkingInput (towerSupply7.geom n).pair.hcharts₁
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
        (towerSupply7.geom n).pair.hcharts₁))
  hRF₀ : ∀ n, ∀ᶠ m in atTop, ∀ I : FibreMarkingInput (towerSupply7.geom n).pair.hcharts₀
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
        (towerSupply7.geom n).pair.hcharts₀))

/-- **The Abel form gives the residual.** -/
def TowerThetaAbel.toResidual (A : TowerThetaAbel) : TowerThetaResidual where
  thetaNull₁ := A.thetaNull₁
  thetaNull₀ := A.thetaNull₀
  torus_h0 := h0_eq_zero_of_spinPicNoSection _ (towerC5_hm₁ 0)
    (by rw [towerC5_hm₁ 0, (towerSupply7.geom 0).card₁]; omega) _ _ (towerFay7_hε₁ 0)
    towerC5_thetaNull₁_zero (A.pic₁ 0)
  h0₁ n := h0_eq_zero_of_spinPicNoSection _ (towerC5_hm₁ (n + 1))
    (by rw [towerC5_hm₁ (n + 1), (towerSupply7.geom (n + 1)).card₁]; omega) _ _
    (towerFay7_hε₁ (n + 1)) (A.thetaNull₁ n) (A.pic₁ (n + 1))
  h0₀ n := h0_eq_zero_of_spinPicNoSection _ (towerC5_hm₀ (n + 1))
    (by rw [towerC5_hm₀ (n + 1), (towerSupply7.geom (n + 1)).card₀]; omega) _ _
    (towerFay7_hε₀ (n + 1)) (A.thetaNull₀ n) (A.pic₀ n)
  hRF₁ := A.hRF₁
  hRF₀ := A.hRF₀

end ArithCoh.Jorgenson.ThetaC5
