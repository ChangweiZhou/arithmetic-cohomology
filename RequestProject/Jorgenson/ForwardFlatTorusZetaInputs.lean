module

public import RequestProject.Jorgenson.ForwardHeatZetaInterface
public import RequestProject.Jorgenson.ForwardFlatTorusHeatGrowth
public import RequestProject.Jorgenson.ForwardSquareTorusHeatExpansion
public import RequestProject.Jorgenson.ForwardFlatTorusZeroMode
public import Mathlib.Tactic.Positivity

/-! Actual spectral-control and square-torus heat-expansion inputs for Mellin
continuation, constructed entirely from the accepted computed spectrum.
Uncompiled candidate. No zeta continuation or determinant value is assumed. -/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardHeatZeta

/-- Actual full-spectrum control from the elliptic coercivity and Poisson bound. -/
def flatTorusSpectralControl (a b : ℝ) (hb : b ≠ 0) :
    SpectralControl (fun k : FlatTorusFrequency => flatTorusEigenvalue a b (k 0) (k 1)) where
  eigenvalue_nonneg := fun k => flatTorusEigenvalue_nonneg a b (k 0) (k 1)
  heat_summable := fun t ht => flatTorusFourierHeat_summable a b t hb ht
  time := Real.pi / flatTorusCoercivity a b
  time_pos := div_pos Real.pi_pos (flatTorusCoercivity_pos a b)
  growth := (2 / (1 - Real.exp (-Real.pi))) ^ 2 * Real.pi / flatTorusCoercivity a b
  growth_nonneg := div_nonneg (mul_nonneg (sq_nonneg _) Real.pi_pos.le)
    (flatTorusCoercivity_pos a b).le
  trace_le := fun t ht ht1 => flatTorusFourierHeat_smallTime a b t hb ht ht1

/-- The square torus has an actual O(t) remainder and computed constant term zero. -/
def squareTorusHeatExpansion :
    TwoTermExpansion (fun k : FlatTorusFrequency => flatTorusEigenvalue 0 1 (k 0) (k 1)) where
  leading := 1 / (4 * Real.pi)
  constantTerm := 0
  exponent := 1
  exponent_pos := zero_lt_one
  time := 1 / (4 * Real.pi)
  time_pos := one_div_pos.mpr (mul_pos (by norm_num) Real.pi_pos)
  errorConstant := 8 * (2 / (1 - Real.exp (-Real.pi))) ^ 2 * Real.exp Real.pi / Real.pi
  errorConstant_nonneg := by positivity
  remainder := fun t ht ht1 => by
    simpa only [Real.rpow_one] using squareTorusFourierHeat_twoTerm t ht ht1

theorem squareTorusHeatExpansion_coefficients :
    squareTorusHeatExpansion.leading = 1 / (4 * Real.pi) ∧
      squareTorusHeatExpansion.constantTerm = 0 := ⟨rfl, rfl⟩

theorem flatTorusSpectral_zero_card (a b : ℝ) (hb : b ≠ 0) :
    Nat.card (ZeroIndex (fun k : FlatTorusFrequency =>
      flatTorusEigenvalue a b (k 0) (k 1))) = 1 :=
  flatTorusFrequency_zero_card a b hb

end ArithCoh.Jorgenson.ForwardFlatTorus
