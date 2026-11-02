import RequestProject.Jorgenson.ForwardFinitePeriodCoercivity

open Filter ArithCoh.Jorgenson.ForwardThetaGaussian
open scoped BigOperators Topology

#check finiteQuadratic_perturbation_bound
#check finitePeriod_eventually_coercive
#check finiteTheta_one_node_of_convergent_schur
#print axioms finiteQuadratic_perturbation_bound
#print axioms finitePeriod_eventually_coercive
#print axioms finiteTheta_one_node_of_convergent_schur

/-- The estimate includes genuine off-diagonal terms and their sharp
factor in the two-dimensional constant-entry example. -/
example (ε : ℝ) (hε : 0 ≤ ε) (v : Fin 2 → ℝ) :
    (∑ i, ∑ j, ε * v i * v j) ≤ ε * 2 * ∑ i, (v i) ^ 2 := by
  simpa using finiteQuadratic_perturbation_bound 2 0 (fun _ _ => ε) ε hε
    (fun _ _ => by simpa using (abs_of_nonneg hε).le) v

/-- No nonempty-index assumption is needed for zero transverse genus. -/
example {α : Type*} (l : Filter α) (A : α → Fin 0 → Fin 0 → ℝ) :
    ∀ᶠ t in l, ∀ v : Fin 0 → ℝ,
      (1 / 2 : ℝ) * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, A t i j * v i * v j := by
  apply finitePeriod_eventually_coercive l 0 A 0 1 (by norm_num)
  · intro v
    simp
  · intro i
    exact Fin.elim0 i
