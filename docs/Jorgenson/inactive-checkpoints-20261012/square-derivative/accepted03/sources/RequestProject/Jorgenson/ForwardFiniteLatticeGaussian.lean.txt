module

public import RequestProject.Jorgenson.ForwardJacobiSeries
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Arbitrary-genus Gaussian lattice convergence

Pending source candidate, outside the active library until focused checking.
The product theorem constructs actual finite-dimensional lattice sums by
induction and absolutely convergent Fubini. The Gaussian result is uniform
in every real shift, using the one-dimensional Hurwitz-kernel bound.
No theta asymptotic or geometric period expansion is assumed.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- Fubini on a genuine integer lattice of arbitrary finite dimension. -/
theorem finiteLatticeProduct_hasSum (g : ℕ)
    (f : Fin g → ℤ → ℝ) (s : Fin g → ℝ)
    (hf : ∀ i, HasSum (f i) (s i)) :
    HasSum (fun m : Fin g → ℤ => ∏ i, f i (m i)) (∏ i, s i) := by
  induction g with
  | zero =>
      simpa using (hasSum_unique (fun _ : Fin 0 → ℤ => (1 : ℝ)))
  | succ g ih =>
      have htail : HasSum (fun m : Fin g → ℤ => ∏ i : Fin g, f i.succ (m i))
          (∏ i : Fin g, s i.succ) :=
        ih (fun i => f i.succ) (fun i => s i.succ) (fun i => hf i.succ)
      have hp := summable_mul_of_summable_norm
        (f := f 0) (g := fun m : Fin g → ℤ => ∏ i : Fin g, f i.succ (m i))
        (hf 0).summable.norm htail.summable.norm
      have hpair : HasSum
          (fun p : ℤ × (Fin g → ℤ) => f 0 p.1 * ∏ i : Fin g, f i.succ (p.2 i))
          (s 0 * ∏ i : Fin g, s i.succ) :=
        HasSum.mul (f := f 0)
          (g := fun m : Fin g → ℤ => ∏ i : Fin g, f i.succ (m i))
          (s := s 0) (t := ∏ i : Fin g, s i.succ) (hf 0) htail hp
      apply (Fin.consEquiv (fun _ : Fin (g + 1) => ℤ)).hasSum_iff.mp
      simpa only [Function.comp_def, Fin.consEquiv_apply,
        Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ] using hpair

/-- The actual translated, isotropic Gaussian on Z^g. -/
def finiteLatticeGaussian (g : ℕ) (shift : Fin g → ℝ) (t : ℝ)
    (m : Fin g → ℤ) : ℝ :=
  Real.exp (-Real.pi * (∑ i, ((m i : ℝ) + shift i) ^ 2) * t)

theorem finiteLatticeGaussian_eq_product (g : ℕ)
    (shift : Fin g → ℝ) (t : ℝ) (m : Fin g → ℤ) :
    finiteLatticeGaussian g shift t m =
      ∏ i, Real.exp (-Real.pi * ((m i : ℝ) + shift i) ^ 2 * t) := by
  unfold finiteLatticeGaussian
  rw [← Real.exp_sum]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]

/-- Absolute lattice convergence with no boundedness condition on the shift. -/
theorem finiteLatticeGaussian_summable (g : ℕ)
    (shift : Fin g → ℝ) (t : ℝ) (ht : 0 < t) :
    Summable (finiteLatticeGaussian g shift t) := by
  have h := finiteLatticeProduct_hasSum g
    (fun i m => Real.exp (-Real.pi * ((m : ℝ) + shift i) ^ 2 * t))
    (fun i => ∑' m : ℤ, Real.exp (-Real.pi * ((m : ℝ) + shift i) ^ 2 * t))
    (fun i => (shiftedGaussian_summable (shift i) t ht).hasSum)
  change Summable (fun m => finiteLatticeGaussian g shift t m)
  simp_rw [finiteLatticeGaussian_eq_product]
  exact h.summable

/-- Factorization of the infinite translated Gaussian lattice sum. -/
theorem finiteLatticeGaussian_tsum_product (g : ℕ)
    (shift : Fin g → ℝ) (t : ℝ) (ht : 0 < t) :
    (∑' m : Fin g → ℤ, finiteLatticeGaussian g shift t m) =
      ∏ i, ∑' m : ℤ, Real.exp (-Real.pi * ((m : ℝ) + shift i) ^ 2 * t) := by
  have h := finiteLatticeProduct_hasSum g
    (fun i m => Real.exp (-Real.pi * ((m : ℝ) + shift i) ^ 2 * t))
    (fun i => ∑' m : ℤ, Real.exp (-Real.pi * ((m : ℝ) + shift i) ^ 2 * t))
    (fun i => (shiftedGaussian_summable (shift i) t ht).hasSum)
  simpa only [finiteLatticeGaussian_eq_product] using h.tsum_eq

/-- A genus-dependent but shift-independent bound on the full lattice sum. -/
theorem finiteLatticeGaussian_tsum_uniform (g : ℕ)
    (shift : Fin g → ℝ) (t : ℝ) (ht : 0 < t) :
    (∑' m : Fin g → ℤ, finiteLatticeGaussian g shift t m) ≤
      (2 / (1 - Real.exp (-Real.pi * t))) ^ g := by
  rw [finiteLatticeGaussian_tsum_product g shift t ht]
  calc
    _ ≤ ∏ _i : Fin g, 2 / (1 - Real.exp (-Real.pi * t)) := by
      apply Finset.prod_le_prod
      · intro i hi
        exact tsum_nonneg (fun _ => (Real.exp_pos _).le)
      · intro i hi
        exact shiftedGaussian_tsum_uniform (shift i) t ht
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end ArithCoh.Jorgenson.ForwardThetaGaussian
