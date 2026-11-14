module

public import RequestProject.Jorgenson.ForwardSquarePositiveHeatDefinitionsCore

public import RequestProject.Jorgenson.ForwardSquareGaussianExpansion
public import RequestProject.Jorgenson.ForwardFlatTorusHeatSummability

/-! The actual Fourier heat sum of the unit square torus has leading term
1/(4*pi*t), zero constant term, and an explicit O(t) remainder. This is an
analytic producer on the computed full spectrum, including the zero mode;
geometric operator/measure normalization remains a separate comparison. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardThetaGaussian

/-- An actual two-term heat expansion with positive remainder exponent one. -/
theorem squareTorusFourierHeat_twoTerm (t : ℝ) (ht : 0 < t)
    (ht1 : t ≤ 1 / (4 * Real.pi)) :
    |(∑' k : Fin 2 → ℤ, Real.exp (-t * flatTorusEigenvalue 0 1 (k 0) (k 1))) -
      (1 / (4 * Real.pi)) / t - 0| ≤
      (8 * (2 / (1 - Real.exp (-Real.pi))) ^ 2 * Real.exp Real.pi / Real.pi) * t := by
  have hp : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hs : 0 < 4 * Real.pi * t := mul_pos hp ht
  have hs1 : 4 * Real.pi * t ≤ 1 := by
    simpa only [mul_comm] using (le_div_iff₀ hp).mp ht1
  have h := squareGaussian_smallTime_twoTerm (4 * Real.pi * t) hs hs1
  rw [squareTorusFourierHeat_eq_gaussian]
  have hlead : (1 / (4 * Real.pi)) / t = 1 / (4 * Real.pi * t) := by rw [div_div]
  rw [sub_zero, hlead]
  convert h using 1
  field_simp [Real.pi_ne_zero]
  <;> ring

end ArithCoh.Jorgenson.ForwardFlatTorus
