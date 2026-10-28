module

public import RequestProject.Jorgenson.Degeneration.FayCauchyCoefficients

/-! # Actual bounded Cauchy coefficients of fixed normalization seeds

Compactness of the fixed unit circle gives a uniform bound on the two regular
seed functions. Their actual Cauchy coefficients therefore form an inhabitant
of the existing coefficient Banach space; no bounded sequence is assumed.
-/

@[expose] public noncomputable section

open Set Topology
open scoped BoundedContinuousFunction

namespace ArithCoh.Jorgenson.Degeneration.Fay

theorem exists_seed_bound (f : Fin 2 → ℂ → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) (Metric.closedBall 0 1)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ i z, z ∈ Metric.sphere (0 : ℂ) 1 → ‖f i z‖ ≤ M := by
  have hb (i : Fin 2) : ∃ M : ℝ, ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f i z‖ ≤ M :=
    (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
      ((hf i).continuousOn.mono Metric.sphere_subset_closedBall)
  choose M hM using hb
  refine ⟨∑ i : Fin 2, |M i|, Finset.sum_nonneg (fun i _ => abs_nonneg (M i)), ?_⟩
  intro i z hz
  exact (hM i z hz).trans ((le_abs_self (M i)).trans
    (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i)))

def fixedSeedBound (f : Fin 2 → ℂ → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) (Metric.closedBall 0 1)) : ℝ :=
  Classical.choose (exists_seed_bound f hf)

theorem fixedSeedBound_spec (f : Fin 2 → ℂ → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) (Metric.closedBall 0 1)) :
    0 ≤ fixedSeedBound f hf ∧ ∀ i z, z ∈ Metric.sphere (0 : ℂ) 1 → ‖f i z‖ ≤ fixedSeedBound f hf :=
  Classical.choose_spec (exists_seed_bound f hf)

def fixedSeedCoefficients (f : Fin 2 → ℂ → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) (Metric.closedBall 0 1)) : CoeffSpace :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun i : CoeffIndex => circleCoefficient (f i.1) 1 i.2) (fixedSeedBound f hf) (fun i => by
      simpa only [one_pow, div_one] using circleCoefficient_norm (f i.1)
        (by norm_num : (0 : ℝ) < 1) ((fixedSeedBound_spec f hf).2 i.1) i.2)

@[simp] theorem fixedSeedCoefficients_apply (f : Fin 2 → ℂ → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) (Metric.closedBall 0 1)) (i : Fin 2) (n : ℕ) :
    fixedSeedCoefficients f hf (i, n) = circleCoefficient (f i) 1 n := rfl

theorem fixedSeedCoefficients_norm (f : Fin 2 → ℂ → ℂ)
    (hf : ∀ i, DifferentiableOn ℂ (f i) (Metric.closedBall 0 1)) :
    ‖fixedSeedCoefficients f hf‖ ≤ fixedSeedBound f hf := by
  apply (BoundedContinuousFunction.norm_le (fixedSeedBound_spec f hf).1).mpr
  intro i
  exact (show ‖circleCoefficient (f i.1) 1 i.2‖ ≤ fixedSeedBound f hf from by
    simpa only [one_pow, div_one] using circleCoefficient_norm (f i.1)
      (by norm_num : (0 : ℝ) < 1) ((fixedSeedBound_spec f hf).2 i.1) i.2)

end ArithCoh.Jorgenson.Degeneration.Fay
