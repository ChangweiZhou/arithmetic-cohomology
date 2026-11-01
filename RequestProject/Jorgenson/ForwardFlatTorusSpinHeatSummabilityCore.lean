module

public import RequestProject.Jorgenson.ForwardFlatTorusHalfFrequencyCore
public import RequestProject.Jorgenson.ForwardFlatTorusHeatSummabilityCore
public import RequestProject.Jorgenson.ForwardFiniteLatticeGaussianCore
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-! Exact original declarations moved to a narrow dependency-ready receiver.
All names and complete statements are preserved; old facades keep their imports. -/

@[expose] public noncomputable section

open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

def spinHalfIndexEigenvalue (a b : ℝ) (ε δ : Bool)
    (k : Fin 2 → ℤ) : ℝ :=
  spinHalfEigenvalue a b ε δ (k 0) (k 1)

def spinHalfFourierHeat (a b : ℝ) (ε δ : Bool) (t : ℝ) : ℝ :=
  ∑' k : Fin 2 → ℤ,
    Real.exp (-t * spinHalfIndexEigenvalue a b ε δ k)

/-- The translated lattice is the EXACT character half-shift
appearing in the genuine original Fourier eigenvalues. -/
def spinHalfGaussianShift (ε δ : Bool) : Fin 2 → ℝ :=
  ![halfTwist ε, halfTwist δ]

theorem spinHalfFourierHeat_summable (a b t : ℝ)
    (hb : b ≠ 0) (ht : 0 < t) (ε δ : Bool) :
    Summable (fun k : Fin 2 → ℤ =>
      Real.exp (-t * spinHalfIndexEigenvalue a b ε δ k)) := by
  let c := flatTorusCoercivity a b
  have hc : 0 < c := flatTorusCoercivity_pos a b
  have htime : 0 < t * c / Real.pi :=
    div_pos (mul_pos ht hc) Real.pi_pos
  have hgauss := finiteLatticeGaussian_summable 2
    (spinHalfGaussianShift ε δ) (t*c/Real.pi) htime
  apply Summable.of_nonneg_of_le
    (fun k => (Real.exp_pos _).le)
    (fun k => ?_) hgauss
  unfold spinHalfIndexEigenvalue spinHalfEigenvalue
  have hq := flatTorusEigenvalue_coercive a b
    (spinHalfFrequencyX ε (k 0))
    (spinHalfFrequencyY δ (k 1)) hb
  unfold finiteLatticeGaussian
  have heq :
      -Real.pi *
        (∑ i : Fin 2, ((k i : ℝ) + spinHalfGaussianShift ε δ i) ^ 2) *
           (t * c / Real.pi) =
        -t * (c *
          ((spinHalfFrequencyX ε (k 0))^2 +
           (spinHalfFrequencyY δ (k 1))^2)) := by
    simp only [Fin.sum_univ_two]
    dsimp [spinHalfGaussianShift,spinHalfFrequencyX,spinHalfFrequencyY]
    field_simp [Real.pi_ne_zero] <;> ring
  rw [heq]
  exact Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hq (neg_nonpos.mpr ht.le))

end ArithCoh.Jorgenson.ForwardFlatTorus

namespace ArithCoh.Jorgenson.ForwardElliptic

open ArithCoh.Jorgenson.ForwardFlatTorus

theorem originalUntwistedSpinEigenvalue_eq_flat
    (a b : ℝ) (k : Fin 2 → ℤ) :
    spinHalfIndexEigenvalue a b false false k =
      flatTorusEigenvalue a b (k 0) (k 1) := by
  simp [spinHalfIndexEigenvalue,spinHalfEigenvalue,
    spinHalfFrequencyX,spinHalfFrequencyY,halfTwist]

end ArithCoh.Jorgenson.ForwardElliptic
