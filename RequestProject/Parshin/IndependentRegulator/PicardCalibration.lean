import Mathlib.Tactic

/-! Actual Picard auxiliary-point equations and conditional height propagation.
We do not construct a Ceresa correspondence or Néron–Tate height here. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.IndependentRegulator

theorem picard_auxiliary_point {K : Type*} [CommRing K] (x t : K)
    (cube : x^3 = t^2-1) : t^2 = x^3+1 := by
  linear_combination -cube

theorem rational_parameter_factorization {K : Type*} [Field K]
    (m n : K) (hn : n ≠ 0) :
    (m/n)^2-1 = ((m-n)*(m+n))/n^2 := by
  field_simp
  ring

/-- Quantitative form of the height deduction. The power-height identity,
polynomial-height bound and fixed-elliptic-curve comparison are explicit inputs.
The conclusion's error is independent of the parameter. -/
theorem picard_height_error (ht hx hpoly hNT Cpoly Cell : ℝ)
    (power_height : 3*hx = hpoly)
    (polynomial_height : |hpoly-2*ht| ≤ Cpoly)
    (elliptic_height : |hNT-hx/2| ≤ Cell) :
    |hNT-ht/3| ≤ Cpoly/6+Cell := by
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp polynomial_height
  obtain ⟨he₁, he₂⟩ := abs_le.mp elliptic_height
  apply abs_le.mpr
  constructor <;> linarith

/-- Propagate a separately supplied positive correspondence coefficient.
This does not identify Ceresa and Gross–Schoen normalizations with each other. -/
theorem cycle_height_error (ht hNT cycle k C : ℝ)
    (hk : 0 ≤ k) (comparison : cycle = k*hNT)
    (elliptic_error : |hNT-ht/3| ≤ C) :
    |cycle-(k/3)*ht| ≤ k*C := by
  rw [comparison]
  calc
    |k*hNT-(k/3)*ht| = |k*(hNT-ht/3)| := by congr 1; ring
    _ = k*|hNT-ht/3| := by rw [abs_mul, abs_of_nonneg hk]
    _ ≤ k*C := mul_le_mul_of_nonneg_left elliptic_error hk

/-- Conditional calibration-to-contact bridge retaining all constants. -/
theorem contact_bound_from_picard_calibration (H G nodes arch ht k E C : ℝ)
    (ledger : G = (7/3)*H+nodes+arch)
    (node_nonneg : 0 ≤ nodes) (arch_lower : -C ≤ arch)
    (calibration : |G-(k/3)*ht| ≤ E) :
    H ≤ (k/7)*ht+(3/7)*(E+C) := by
  have upper := (abs_le.mp calibration).2
  linarith

/-- A fixed auxiliary invariant cannot control arbitrary independent depth. -/
theorem fixed_auxiliary_height_cannot_bound_depth (aux K : ℝ) :
    ∃ depth : ℝ, aux+K < depth := ⟨aux+K+1, by linarith⟩

end ArithCoh.Parshin.IndependentRegulator
