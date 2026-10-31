module

public import RequestProject.Jorgenson.ModelHeat.SpinCollarLimit
public import RequestProject.Jorgenson.Degeneration.HyperbolicSpinPeriodization

/-!
# Bridge: `spinHypKernel` is Codex's `Cylinder.spinPeriodization` of `spinKernel`

Codex's `HyperbolicSpinPeriodization.lean` builds the alternating orbital series
`spinPeriodization ℓ K z w = Σ_n (-1)^n K z (e^{ℓ n} w)` over a *supplied* kernel `K : ℍ → ℍ → ℂ`.
It proves absolute convergence from a Gaussian hypothesis `‖K z w‖ ≤ C e^{-a d(z,w)²}`, and NS
monodromy from diagonal deck invariance of `K`. This file shows that every `SpinProfile` kernel
meets both hypotheses, and that `spinHypKernel` *is* that series.

* `spinHypKernel_eq_spinPeriodization`
* `summable_spinPeriodization_spinKernel` (Codex's summability, instantiated)
* `spinPeriodization_spinKernel_deck_left/right` (Codex's NS monodromy, instantiated)
-/

@[expose] public noncomputable section

open Real Set Filter Topology UpperHalfPlane

namespace ArithCoh.Jorgenson.ModelHeat

theorem hyperbolicDilation_int_eq_dil (ℓ : ℝ) (n : ℤ) (w : ℍ) :
    Degeneration.Cylinder.hyperbolicDilation ℓ n w = dil ℓ n w := by
  apply UpperHalfPlane.ext
  change (Real.exp (ℓ * n) : ℂ) * w = _
  rw [coe_dil, mul_comm ℓ]

theorem hyperbolicDilation_one_eq_dil (ℓ : ℝ) (w : ℍ) :
    Degeneration.Cylinder.hyperbolicDilation ℓ 1 w = dil ℓ 1 w := by
  rw [← hyperbolicDilation_int_eq_dil]; norm_num

/-- `spinHypKernel` is Codex's alternating orbital series of the spinor h-kernel. -/
theorem spinHypKernel_eq_spinPeriodization (F : SpinProfile) (ℓ t : ℝ) (z w : ℍ) :
    spinHypKernel F ℓ t z w =
      Degeneration.Cylinder.spinPeriodization ℓ (spinKernel F t) z w := by
  unfold spinHypKernel spinHypTerm Degeneration.Cylinder.spinPeriodization
    Degeneration.Cylinder.spinDeckPhase
  congr 1; funext n; rw [hyperbolicDilation_int_eq_dil]

/-- Codex's summability theorem applies to `spinKernel F t`, with `a = 1/(4t)`. -/
theorem summable_spinPeriodization_spinKernel (F : SpinProfile) {ℓ t : ℝ} (hℓ : ℓ ≠ 0)
    (ht : 0 < t) (z w : ℍ) :
    Summable (fun n : ℤ => Degeneration.Cylinder.spinDeckPhase n *
      spinKernel F t z (Degeneration.Cylinder.hyperbolicDilation ℓ n w)) :=
  Degeneration.Cylinder.spinPeriodization_summable hℓ (spinKernel F t)
    (by positivity : (0 : ℝ) < 1 / (4 * t)) (norm_spinKernel_le_gaussian F ht) z w

theorem spinKernel_hyperbolicDilation (F : SpinProfile) (t ℓ : ℝ) (z w : ℍ) :
    spinKernel F t (Degeneration.Cylinder.hyperbolicDilation ℓ 1 z)
      (Degeneration.Cylinder.hyperbolicDilation ℓ 1 w) = spinKernel F t z w := by
  rw [hyperbolicDilation_one_eq_dil, hyperbolicDilation_one_eq_dil]
  exact spinKernel_dil F t ℓ 1 z w

/-- Codex's NS monodromy, instantiated (second variable). -/
theorem spinPeriodization_spinKernel_deck_right (F : SpinProfile) (ℓ t : ℝ) (z w : ℍ) :
    Degeneration.Cylinder.spinPeriodization ℓ (spinKernel F t) z
        (Degeneration.Cylinder.hyperbolicDilation ℓ 1 w) =
      -Degeneration.Cylinder.spinPeriodization ℓ (spinKernel F t) z w :=
  Degeneration.Cylinder.spinPeriodization_deck_right ℓ _ z w

/-- Codex's NS monodromy, instantiated (first variable; uses diagonal deck invariance). -/
theorem spinPeriodization_spinKernel_deck_left (F : SpinProfile) (ℓ t : ℝ) (z w : ℍ) :
    Degeneration.Cylinder.spinPeriodization ℓ (spinKernel F t)
        (Degeneration.Cylinder.hyperbolicDilation ℓ 1 z) w =
      -Degeneration.Cylinder.spinPeriodization ℓ (spinKernel F t) z w :=
  Degeneration.Cylinder.spinPeriodization_deck_left ℓ _ (spinKernel_hyperbolicDilation F t ℓ) z w

end ArithCoh.Jorgenson.ModelHeat
