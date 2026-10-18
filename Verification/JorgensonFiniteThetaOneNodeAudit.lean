import RequestProject.Jorgenson.ForwardFiniteThetaOneNode

open scoped BigOperators Topology
open Filter ArithCoh.Jorgenson.ForwardThetaGaussian

#check fullBlockQuadratic_complete_square
#check finite_centered_shift_square_lower
#check finiteLatticeProduct_hasSum
#check finiteLatticeGaussian_summable
#check finiteLatticeGaussian_tsum_uniform
#check finiteThetaTerm_summable
#check finiteTheta_tendsto
#check finiteTheta_norm_tsum_uniform
#check finiteTheta_all_modes_summable
#check finiteTheta_all_modes_fubini
#check finiteTheta_one_node_tendsto
#check finiteTheta_one_node_of_schur
#check finiteTheta_one_node_log_norm

#print axioms finiteLatticeProduct_hasSum
#print axioms fullBlockQuadratic_complete_square
#print axioms finite_centered_shift_square_lower
#print axioms finiteLatticeGaussian_summable
#print axioms finiteLatticeGaussian_tsum_uniform
#print axioms finiteThetaTerm_summable
#print axioms finiteTheta_tendsto
#print axioms finiteTheta_norm_tsum_uniform
#print axioms finiteTheta_all_modes_summable
#print axioms finiteTheta_all_modes_fubini
#print axioms finiteTheta_one_node_tendsto
#print axioms finiteTheta_one_node_of_schur
#print axioms finiteTheta_one_node_log_norm

/-- The genus-zero transverse lattice has one point, not zero points. -/
example (t : ℝ) (ht : 0 < t) :
    (∑' m : Fin 0 → ℤ, finiteLatticeGaussian 0 0 t m) = 1 := by
  simpa using finiteLatticeGaussian_tsum_product 0 0 t ht

/-- Subtracting 1/4 only once, outside the centered-coordinate sum,
is false already in two dimensions. The repaired statement sums it. -/
example : ¬ ((∑ _i : Fin 2, (1 : ℝ) ^ 2 / 2) - 1 / 4 ≤
    ∑ _i : Fin 2, ((1 : ℝ) + (-1 / 2)) ^ 2) := by
  norm_num

/-- The one-node endpoint admits every natural transverse genus. -/
example {α : Type*} (l : Filter α) (g : ℕ)
    (Q : α → ℤ → (Fin g → ℤ) → ℂ) (Q0 : (Fin g → ℤ) → ℂ)
    (A : α → Fin g → Fin g → ℝ) (d : α → Fin g → ℝ)
    (κ : α → ℝ) (c : ℝ) (hc : 0 < c) (hκ : Tendsto κ l atTop)
    (hA : ∀ᶠ t in l, ∀ v : Fin g → ℝ,
      c * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, A t i j * v i * v j)
    (hIm : ∀ᶠ t in l, ∀ n m,
      (Q t n m).im = fullBlockQuadratic Finset.univ (A t)
        (fun i => (m i : ℝ)) (d t) (κ t) (n : ℝ))
    (hzero : ∀ m, Tendsto (fun t => Q t 0 m) l (𝓝 (Q0 m))) :
    Tendsto
      (fun t => ∑' p : ℤ × (Fin g → ℤ), finiteThetaTerm g (Q t p.1) p.2)
      l (𝓝 (∑' m : Fin g → ℤ, finiteThetaTerm g Q0 m)) :=
  finiteTheta_one_node_of_schur l g Q Q0 A d κ c hc hκ hA hIm hzero
