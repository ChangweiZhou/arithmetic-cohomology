module

public import RequestProject.Jorgenson.ForwardFiniteThetaDomination
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Field

/-!
# The arbitrary-genus one-node theta limit

Uncompiled source candidate, outside the active full-build target.

Two applications of dominated convergence suffice: coefficient convergence
gives the transverse zero-mode limit, and a fixed Gaussian in the normal
integer dominates the outer sum. Every nonzero normal mode vanishes when
the Schur complement tends to infinity. No quantitative tail estimate or
multi-node theorem is needed.

The explicit hypotheses are analytic properties of the actual quadratic
coefficients. Producing these coefficients, their integral characteristic,
their Schur bound and their limits from a compact geometric family remains
a separate, indispensable obligation.
-/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- The actual full lattice theta series converges to its transverse
zero mode under one-node Schur coercivity and coefficient convergence.
The transverse genus is arbitrary, including zero. -/
theorem finiteTheta_one_node_tendsto {α : Type*} (l : Filter α) (g : ℕ)
    (Q : α → ℤ → (Fin g → ℤ) → ℂ) (Q0 : (Fin g → ℤ) → ℂ)
    (shift : α → ℤ → Fin g → ℝ) (κ : α → ℝ) (c : ℝ) (hc : 0 < c)
    (hκ : Tendsto κ l atTop)
    (hQ : ∀ᶠ t in l, ∀ n m,
      c * (∑ i, ((m i : ℝ) + shift t n i) ^ 2) +
        κ t * (n : ℝ) ^ 2 ≤ (Q t n m).im)
    (hshift : ∀ᶠ t in l, shift t 0 = 0)
    (hzero : ∀ m, Tendsto (fun t => Q t 0 m) l (𝓝 (Q0 m))) :
    Tendsto
      (fun t => ∑' p : ℤ × (Fin g → ℤ), finiteThetaTerm g (Q t p.1) p.2)
      l (𝓝 (∑' m : Fin g → ℤ, finiteThetaTerm g Q0 m)) := by
  classical
  let C : ℝ := (2 / (1 - Real.exp (-Real.pi * c))) ^ g
  have hden : 0 < 1 - Real.exp (-Real.pi * c) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    simpa only [neg_mul] using (neg_lt_zero.mpr (mul_pos Real.pi_pos hc))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hκ1 : ∀ᶠ t in l, 1 ≤ κ t := hκ.eventually (eventually_ge_atTop 1)
  have hzeroBound : ∀ᶠ t in l, ∀ m,
      c * (∑ i, ((m i : ℝ) + (0 : Fin g → ℝ) i) ^ 2) + 0 ≤
        (Q t 0 m).im := by
    filter_upwards [hQ, hshift] with t ht hs
    intro m
    simpa only [hs, Int.cast_zero, zero_pow (by decide : 2 ≠ 0), mul_zero,
      add_zero] using ht 0 m
  have hz := finiteTheta_tendsto l g (fun t => Q t 0) Q0 0 c 0 hc
    hzeroBound hzero
  have hnormal : Summable (fun n : ℤ => Real.exp (-Real.pi * (n : ℝ) ^ 2)) := by
    simpa only [add_zero, mul_one] using shiftedGaussian_summable 0 1 zero_lt_one
  have hbound : ∀ᶠ t in l, ∀ n : ℤ,
      ‖∑' m : Fin g → ℤ, finiteThetaTerm g (Q t n) m‖ ≤
        Real.exp (-Real.pi * (n : ℝ) ^ 2) * C := by
    filter_upwards [hQ, hκ1] with t ht hk
    intro n
    apply (finiteTheta_tsum_uniform g (Q t n) (shift t n) c
      (κ t * (n : ℝ) ^ 2) hc (ht n)).trans
    apply mul_le_mul_of_nonneg_right _ hC
    apply Real.exp_le_exp.mpr
    have hm := mul_le_mul_of_nonneg_right hk (sq_nonneg (n : ℝ))
    simpa only [one_mul] using
      mul_le_mul_of_nonpos_left hm (neg_nonpos.mpr Real.pi_pos.le)
  have hmode (n : ℤ) :
      Tendsto (fun t => ∑' m : Fin g → ℤ, finiteThetaTerm g (Q t n) m) l
        (𝓝 (if n = 0 then ∑' m : Fin g → ℤ, finiteThetaTerm g Q0 m else 0)) := by
    by_cases hn : n = 0
    · subst n
      simpa only [if_pos rfl] using hz
    · rw [if_neg hn]
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
      have hp : 0 < Real.pi * (n : ℝ) ^ 2 :=
        mul_pos Real.pi_pos (sq_pos_of_ne_zero hnR)
      have he : Tendsto (fun t => Real.exp (-Real.pi * (κ t * (n : ℝ) ^ 2)))
          l (𝓝 0) := by
        apply Tendsto.congr' (f₁ := fun t =>
          Real.exp (-(Real.pi * (n : ℝ) ^ 2 * κ t)))
          (Eventually.of_forall (fun t => by congr 1; ring))
        exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (hκ.const_mul_atTop hp)
      apply squeeze_zero_norm' (a := fun t =>
        Real.exp (-Real.pi * (κ t * (n : ℝ) ^ 2)) * C)
      · filter_upwards [hQ] with t ht
        exact finiteTheta_tsum_uniform g (Q t n) (shift t n) c
          (κ t * (n : ℝ) ^ 2) hc (ht n)
      · simpa only [zero_mul] using he.mul_const C
  have hout := tendsto_tsum_of_dominated_convergence
    (hnormal.mul_right C) hmode hbound
  have hiter : Tendsto
      (fun t => ∑' n : ℤ, ∑' m : Fin g → ℤ, finiteThetaTerm g (Q t n) m)
      l (𝓝 (∑' m : Fin g → ℤ, finiteThetaTerm g Q0 m)) := by
    simpa only [tsum_ite_eq] using hout
  apply hiter.congr'
  filter_upwards [hQ, hκ1] with t ht hk
  exact (finiteTheta_all_modes_fubini g (Q t) (shift t) c (κ t) hc
    (lt_of_lt_of_le zero_lt_one hk) ht).symm

/-- Matrix-level version for the expanded Schur block. Uniform positive
definiteness is required only on the transverse real block. The integer
normal mode shifts the transverse lattice by `n * d`, so its zero-mode
shift vanishes automatically. Identifying this exact imaginary block for
geometric periods is explicit, rather than hidden in theta-limit data. -/
theorem finiteTheta_one_node_of_schur {α : Type*} (l : Filter α) (g : ℕ)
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
      l (𝓝 (∑' m : Fin g → ℤ, finiteThetaTerm g Q0 m)) := by
  apply finiteTheta_one_node_tendsto l g Q Q0
    (fun t n i => (n : ℝ) * d t i) κ c hc hκ
  · filter_upwards [hA, hIm] with t ht hQ
    intro n m
    rw [hQ n m, fullBlockQuadratic_complete_square]
    unfold shiftedBlockQuadratic
    exact add_le_add (ht (fun i => (m i : ℝ) + (n : ℝ) * d t i)) le_rfl
  · exact Eventually.of_forall (fun t => by ext i; simp)
  · exact hzero

/-- The logarithm of the actual unnormalized theta norm converges when
the limiting theta value is nonzero. The polarization determinant factor
in the geometric normalized metric is not included in this statement. -/
theorem finiteTheta_one_node_log_norm {α : Type*} (l : Filter α) (g : ℕ)
    (Q : α → ℤ → (Fin g → ℤ) → ℂ) (Q0 : (Fin g → ℤ) → ℂ)
    (A : α → Fin g → Fin g → ℝ) (d : α → Fin g → ℝ)
    (κ : α → ℝ) (c : ℝ) (hc : 0 < c) (hκ : Tendsto κ l atTop)
    (hA : ∀ᶠ t in l, ∀ v : Fin g → ℝ,
      c * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, A t i j * v i * v j)
    (hIm : ∀ᶠ t in l, ∀ n m,
      (Q t n m).im = fullBlockQuadratic Finset.univ (A t)
        (fun i => (m i : ℝ)) (d t) (κ t) (n : ℝ))
    (hzero : ∀ m, Tendsto (fun t => Q t 0 m) l (𝓝 (Q0 m)))
    (hne : (∑' m : Fin g → ℤ, finiteThetaTerm g Q0 m) ≠ 0) :
    Tendsto
      (fun t => Real.log
        (‖∑' p : ℤ × (Fin g → ℤ), finiteThetaTerm g (Q t p.1) p.2‖ ^ 2))
      l (𝓝 (Real.log (‖∑' m : Fin g → ℤ, finiteThetaTerm g Q0 m‖ ^ 2))) := by
  exact ((finiteTheta_one_node_of_schur l g Q Q0 A d κ c hc hκ hA hIm hzero).norm.pow 2).log
    (pow_ne_zero 2 (ne_of_gt (norm_pos_iff.mpr hne)))

end ArithCoh.Jorgenson.ForwardThetaGaussian
