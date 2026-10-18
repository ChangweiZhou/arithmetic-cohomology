import RequestProject.Jorgenson.ForwardFinitePositiveCoercivity

open ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators

#check finitePositiveQuadratic_exists_coercivity
#print axioms finitePositiveQuadratic_exists_coercivity

example (A : Fin 0 → Fin 0 → ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin 0 → ℝ,
      c * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, A i j * v i * v j := by
  apply finitePositiveQuadratic_exists_coercivity
  intro v hv
  exact (hv (Subsingleton.elim _ _)).elim

example (a : ℝ) (ha : 0 < a) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin 1 → ℝ,
      c * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, a * v i * v j := by
  apply finitePositiveQuadratic_exists_coercivity 1 (fun _ _ => a)
  intro v hv
  have hv0 : v 0 ≠ 0 := by
    intro h
    apply hv
    ext i
    have hi : i = 0 := Subsingleton.elim _ _
    simpa only [hi, Pi.zero_apply] using h
  simpa [pow_two, mul_assoc] using mul_pos ha (sq_pos_of_ne_zero hv0)
