module

public import RequestProject.Jorgenson.ForwardFlatTorusHeatSummability
public import RequestProject.Jorgenson.ForwardFiniteGaussianPoisson

/-! UNCOMPILED: actual positive-time Fourier heat series has the correct O(1/t)
dimensional bound. No small-time leading coefficient is postulated. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardFlatTorus

open ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Explicit sharp-dimensional growth of the actual full Fourier heat series. -/
theorem flatTorusFourierHeat_smallTime (a b t : ℝ) (hb : b ≠ 0)
    (ht : 0 < t) (ht1 : t ≤ Real.pi / flatTorusCoercivity a b) :
    (∑' k : Fin 2 → ℤ, Real.exp (-t * flatTorusEigenvalue a b (k 0) (k 1))) ≤
      ((2 / (1 - Real.exp (-Real.pi))) ^ 2 * Real.pi /
        flatTorusCoercivity a b) / t := by
  let c := flatTorusCoercivity a b
  have hc : 0 < c := flatTorusCoercivity_pos a b
  have hs : 0 < t * c / Real.pi := div_pos (mul_pos ht hc) Real.pi_pos
  have hs1 : t * c / Real.pi ≤ 1 := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    simpa only [one_mul] using (le_div_iff₀ hc).mp ht1
  have hmajor (k : Fin 2 → ℤ) :
      Real.exp (-t * flatTorusEigenvalue a b (k 0) (k 1)) ≤
        finiteLatticeGaussian 2 (fun _ => 0) (t * c / Real.pi) k := by
    unfold finiteLatticeGaussian
    apply Real.exp_le_exp.mpr
    have hq := flatTorusEigenvalue_coercive a b (k 0) (k 1) hb
    have heq : -Real.pi * (∑ i : Fin 2, ((k i : ℝ) + 0) ^ 2) *
        (t * c / Real.pi) = -t * (c * ((k 0 : ℝ) ^ 2 + (k 1 : ℝ) ^ 2)) := by
      simp only [Fin.sum_univ_two, add_zero]
      field_simp [Real.pi_ne_zero]
    rw [heq]
    exact mul_le_mul_of_nonpos_left hq (neg_nonpos.mpr ht.le)
  calc
    _ ≤ ∑' k : Fin 2 → ℤ, finiteLatticeGaussian 2 (fun _ => 0) (t * c / Real.pi) k :=
      (flatTorusFourierHeat_summable a b t hb ht).tsum_le_tsum hmajor
        (finiteLatticeGaussian_summable 2 _ _ hs)
    _ ≤ (2 / (1 - Real.exp (-Real.pi))) ^ 2 / (t * c / Real.pi) :=
      finiteLatticeGaussian_two_smallTime _ hs hs1
    _ = _ := by
      dsimp only [c] at hc ⊢
      field_simp [hc.ne', ht.ne', Real.pi_ne_zero] <;> ring

end ArithCoh.Jorgenson.ForwardFlatTorus
