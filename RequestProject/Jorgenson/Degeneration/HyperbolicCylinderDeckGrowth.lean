module
public import RequestProject.Jorgenson.Degeneration.HyperbolicCylinderDistance

/-! # Actual hyperbolic deck displacement grows with the integer translate -/
@[expose] public noncomputable section
namespace ArithCoh.Jorgenson.Degeneration.Cylinder

def deckHeightOffset (ℓ r θ s φ : ℝ) : ℝ :=
  ℓ * (θ - φ) - Real.log (Real.cosh r) + Real.log (Real.cosh s)

theorem deck_displacement_growth (ℓ r θ s φ : ℝ) (n : ℤ) :
    |ℓ| * |(n : ℝ)| ≤
      dist (point ℓ r θ) (hyperbolicDilation ℓ n (point ℓ s φ)) +
        |deckHeightOffset ℓ r θ s φ| := by
  have hd := point_deck_log_height_le_distance ℓ r θ s φ n
  have he : ℓ * (θ - φ - n) - Real.log (Real.cosh r) + Real.log (Real.cosh s) =
      deckHeightOffset ℓ r θ s φ - ℓ * n := by unfold deckHeightOffset; ring
  rw [he] at hd
  have hh : |ℓ * n| ≤ |deckHeightOffset ℓ r θ s φ - ℓ * n| +
      |deckHeightOffset ℓ r θ s φ| := by
    calc
      |ℓ * n| = |(deckHeightOffset ℓ r θ s φ - ℓ * n) - deckHeightOffset ℓ r θ s φ| := by
        rw [show (deckHeightOffset ℓ r θ s φ - ℓ * n) - deckHeightOffset ℓ r θ s φ =
          -(ℓ * n) by ring, abs_neg]
      _ ≤ _ := abs_sub _ _
  rw [abs_mul] at hh
  linarith

/-- A quadratic lower bound suitable for genuine Gaussian orbital sums. -/
theorem deck_distance_sq_lower (ℓ r θ s φ : ℝ) (n : ℤ) :
    ℓ ^ 2 * (n : ℝ) ^ 2 / 2 - deckHeightOffset ℓ r θ s φ ^ 2 ≤
      dist (point ℓ r θ) (hyperbolicDilation ℓ n (point ℓ s φ)) ^ 2 := by
  have hh := deck_displacement_growth ℓ r θ s φ n
  have hd := dist_nonneg (x := point ℓ r θ) (y := hyperbolicDilation ℓ n (point ℓ s φ))
  have hC := abs_nonneg (deckHeightOffset ℓ r θ s φ)
  have hM := mul_self_le_mul_self (mul_nonneg (abs_nonneg ℓ) (abs_nonneg (n : ℝ))) hh
  nlinarith [sq_abs ℓ, sq_abs (n : ℝ), sq_abs (deckHeightOffset ℓ r θ s φ),
    sq_nonneg (dist (point ℓ r θ) (hyperbolicDilation ℓ n (point ℓ s φ)) -
      |deckHeightOffset ℓ r θ s φ|)]

end ArithCoh.Jorgenson.Degeneration.Cylinder
