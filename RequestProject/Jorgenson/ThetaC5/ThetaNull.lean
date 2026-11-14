module

public import RequestProject.Jorgenson.ThetaC5.Genus
public import RequestProject.Jorgenson.Degeneration.PairZeroTorusMarking

/-!
# C5 on the route-D tower: `BaseSpinPointOffW` from a theta-null

* `riemannTheta_zero_ne_zero_of_re_eq_zero`: for a period matrix `Ω = i·Y` (all real parts `0`,
  `Y > 0`), `θ(0, Ω) = Σ_n exp(−π nᵀYn) > 0`;
* **`baseSpinPointOffW_of_theta_ne_zero`**: on a base with spin characteristic `0`,
  `θ(0, Ω) ≠ 0` gives the theta-free residual `BaseSpinPointOffW` (Riemann's theorem
  `theta_ne_zero_iff_not_spinPointOnW`; the spin characteristic is unique);
* **`towerC5_hR₁_zero`**: `hR₁ 0` for the tower (the torus base of pair 0 has `Ω = (i)`);
* `towerFay7_ε₁`, `towerFay7_ε₀`: every base spin characteristic of the tower is `0`.
-/

@[expose] public noncomputable section

open Set Filter Topology Complex

set_option linter.unusedSectionVars false
set_option autoImplicit false

namespace ArithCoh.Jorgenson.ThetaC5

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.ForwardJorgensonM0 ArithCoh.Jorgenson.ForwardJorgensonM0v2
open ArithCoh.Jorgenson.ForwardJorgensonM0v7
open ArithCoh.Jorgenson.ThetaBridge ArithCoh.Jorgenson.ThetaRiemannBridge

/-! ### Theta-nulls of purely imaginary period matrices -/

/-- **`θ(0, iY) > 0`**: for a period matrix with vanishing real parts and positive definite
imaginary part, the Riemann theta-null does not vanish. -/
theorem riemannTheta_zero_ne_zero_of_re_eq_zero {ι : Type} [Fintype ι] [DecidableEq ι]
    {Ω : Matrix ι ι ℂ} (hpos : (Ω.map Complex.im).PosDef) (hre : ∀ i j, (Ω i j).re = 0) :
    ArithCoh.Theta.riemannTheta Ω 0 ≠ 0 := by
  set r : (ι → ℤ) → ℝ := fun n =>
    Real.exp (-(Real.pi * ∑ i, ∑ j, (n i : ℝ) * (Ω i j).im * (n j : ℝ))) with hr
  have hterm : ∀ n, ArithCoh.Theta.thetaTerm Ω 0 n = (r n : ℂ) := by
    intro n
    have hΩ : ∀ i j, (n i : ℂ) * Ω i j * (n j : ℂ) =
        (((n i : ℝ) * (Ω i j).im * (n j : ℝ) : ℝ) : ℂ) * I := by
      intro i j
      have h : Ω i j = ((Ω i j).im : ℂ) * I := by
        apply Complex.ext <;> simp [hre i j]
      conv_lhs => rw [h]
      push_cast
      ring
    simp only [ArithCoh.Theta.thetaTerm, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      add_zero, hr]
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hΩ i j)),
      Complex.ofReal_exp]
    congr 1
    simp only [← Finset.sum_mul]
    push_cast
    linear_combination (↑Real.pi * ∑ i, ∑ j, ((n i : ℂ) * ((Ω i j).im : ℂ) * (n j : ℂ))) *
      Complex.I_mul_I
  have hsumC : Summable (fun n => (r n : ℂ)) :=
    (ArithCoh.Theta.summable_thetaTerm hpos 0).congr hterm
  have hsum : Summable r := Complex.summable_ofReal.mp hsumC
  have h : ArithCoh.Theta.riemannTheta Ω 0 = ((∑' n, r n : ℝ) : ℂ) := by
    rw [ArithCoh.Theta.riemannTheta, Complex.ofReal_tsum]
    exact tsum_congr hterm
  rw [h, Complex.ofReal_ne_zero]
  exact (hsum.tsum_pos (fun n => (Real.exp_pos _).le) 0 (Real.exp_pos _)).ne'

section Base

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M] [PreconnectedSpace M]
  {S : FiniteHolAtlas.{0} M} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The imaginary part of a period matrix of rank `genus` is positive definite. -/
theorem periodMatrix_im_posDef (m : ArithCoh.Theta.SymplecticMarking S κ)
    (hm : ArithCoh.Theta.GenusEqMarkingCard S m) :
    ((ArithCoh.Theta.periodMatrix S m).map Complex.im).PosDef :=
  (m.toNondegChainMarking hm).isSiegel.2

/-- **`BaseSpinPointOffW` from the theta-null**: at spin characteristic `0`,
`θ(0, Ω) ≠ 0` gives `BaseSpinPointOffW` (Riemann's theorem). -/
theorem baseSpinPointOffW_of_theta_ne_zero [Nonempty M]
    (m : ArithCoh.Theta.SymplecticMarking S κ) (hm : ArithCoh.Theta.GenusEqMarkingCard S m)
    (c : ArithCoh.Theta.LineCocycle S) (hc : ArithCoh.Theta.SpinData S c)
    (h0 : ArithCoh.Theta.IsSpinCharacteristic S m c hc 0)
    (hθ : ArithCoh.Theta.riemannTheta (ArithCoh.Theta.periodMatrix S m) 0 ≠ 0) :
    BaseSpinPointOffW m hm c hc := by
  intro hg
  obtain ⟨p₀⟩ := ‹Nonempty M›
  refine ⟨p₀, fun ε hε => ?_⟩
  have hε0 : ε = 0 := hε.trans h0.symm
  subst hε0
  rw [← theta_ne_zero_iff_not_spinPointOnW m hm p₀ hg 0, ArithCoh.Theta.HalfChar.theta_zero]
  exact hθ

/-- The converse: `BaseSpinPointOffW` in positive genus gives the theta-null. -/
theorem theta_ne_zero_of_baseSpinPointOffW
    (m : ArithCoh.Theta.SymplecticMarking S κ) (hm : ArithCoh.Theta.GenusEqMarkingCard S m)
    (c : ArithCoh.Theta.LineCocycle S) (hc : ArithCoh.Theta.SpinData S c)
    (h0 : ArithCoh.Theta.IsSpinCharacteristic S m c hc 0) (hg : 0 < ArithCoh.Theta.genus S)
    (hR : BaseSpinPointOffW m hm c hc) :
    ArithCoh.Theta.riemannTheta (ArithCoh.Theta.periodMatrix S m) 0 ≠ 0 := by
  obtain ⟨p₀, hp⟩ := hR hg
  rw [← ArithCoh.Theta.HalfChar.theta_zero, theta_ne_zero_iff_not_spinPointOnW m hm p₀ hg 0]
  exact hp 0 h0

end Base

/-! ### The tower -/

theorem towerFay7_ε₁ (n : ℕ) : (towerFay7.fay n).ε₁ = 0 := by
  cases n <;> rfl

theorem towerFay7_ε₀ (n : ℕ) : (towerFay7.fay n).ε₀ = 0 := by
  cases n <;> rfl

theorem towerFay7_hε₁ (n : ℕ) : ArithCoh.Theta.IsSpinCharacteristic (towerSupply7.geom n).pair.S₁
    (towerFay7.fay n).mB₁ (spinCocycle (towerSupply7.geom n).pair.Q₁)
    (spinData_spinCocycle (towerSupply7.geom n).pair.Q₁) 0 :=
  towerFay7_ε₁ n ▸ (towerFay7.fay n).hε₁

theorem towerFay7_hε₀ (n : ℕ) : ArithCoh.Theta.IsSpinCharacteristic (towerSupply7.geom n).pair.S₀
    (towerFay7.fay n).mB₀ (spinCocycle (towerSupply7.geom n).pair.Q₀)
    (spinData_spinCocycle (towerSupply7.geom n).pair.Q₀) 0 :=
  towerFay7_ε₀ n ▸ (towerFay7.fay n).hε₀

/-- The period matrix of the torus base of pair 0 is `(i)`. -/
theorem towerFay7_periodMatrix₁_zero :
    ArithCoh.Theta.periodMatrix (towerSupply7.geom 0).pair.S₁ (towerFay7.fay 0).mB₁ =
      fun _ _ => (1 : ℂ) * I :=
  Degeneration.PairZero.torusMarking_periodMatrix 1 one_pos (Degeneration.PairZero.torusAreaIdentity 1 one_pos)

/-- **`θ(0, i) ≠ 0`** for the torus base of pair 0. -/
theorem towerC5_thetaNull₁_zero :
    ArithCoh.Theta.riemannTheta
      (ArithCoh.Theta.periodMatrix (towerSupply7.geom 0).pair.S₁ (towerFay7.fay 0).mB₁) 0 ≠ 0 :=
  riemannTheta_zero_ne_zero_of_re_eq_zero (periodMatrix_im_posDef _ (towerC5_hm₁ 0))
    (fun i j => by rw [towerFay7_periodMatrix₁_zero]; simp)

/-- **`hR₁ 0`** for the tower. -/
theorem towerC5_hR₁_zero :
    BaseSpinPointOffW (towerFay7.fay 0).mB₁ (towerC5_hm₁ 0)
      (spinCocycle (towerSupply7.geom 0).pair.Q₁)
      (spinData_spinCocycle (towerSupply7.geom 0).pair.Q₁) :=
  baseSpinPointOffW_of_theta_ne_zero _ _ _ _ (towerFay7_hε₁ 0) towerC5_thetaNull₁_zero

end ArithCoh.Jorgenson.ThetaC5
