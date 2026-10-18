module

public import RequestProject.Jorgenson.ForwardFiniteThetaOneNode
public import Mathlib.Order.Filter.Finite

/-!
# Coercivity from convergent finite period blocks

UNCOMPILED CANDIDATE. This file is outside the active module target.
The estimate uses every matrix entry and works in arbitrary dimension,
including zero. No uniform-in-the-family lower bound is assumed.
The limiting block's coercivity and actual geometric period identification
remain explicit, separate inputs.
-/

@[expose] public noncomputable section

open Filter
open scoped BigOperators Topology

namespace ArithCoh.Jorgenson.ForwardThetaGaussian

/-- An entrywise perturbation bound controls the entire quadratic form. -/
theorem finiteQuadratic_perturbation_bound (g : ℕ)
    (A A0 : Fin g → Fin g → ℝ) (ε : ℝ) (hε : 0 ≤ ε)
    (hentry : ∀ i j, |A0 i j - A i j| ≤ ε) (v : Fin g → ℝ) :
    (∑ i, ∑ j, (A0 i j - A i j) * v i * v j) ≤
      ε * (g : ℝ) * ∑ i, (v i) ^ 2 := by
  have hpair (i j : Fin g) :
      (A0 i j - A i j) * v i * v j ≤ ε * ((v i) ^ 2 + (v j) ^ 2) / 2 := by
    have hab : |v i| * |v j| ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := by
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    calc
      _ ≤ |(A0 i j - A i j) * v i * v j| := le_abs_self _
      _ = |A0 i j - A i j| * (|v i| * |v j|) := by
        rw [abs_mul, abs_mul]; ring
      _ ≤ ε * (|v i| * |v j|) :=
        mul_le_mul_of_nonneg_right (hentry i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ ≤ ε * (((v i) ^ 2 + (v j) ^ 2) / 2) :=
        mul_le_mul_of_nonneg_left hab hε
      _ = _ := by ring
  calc
    _ ≤ ∑ i, ∑ j, ε * ((v i) ^ 2 + (v j) ^ 2) / 2 :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpair i j))
    _ = _ := by
      have hsum : (∑ i, ∑ j, ((v i) ^ 2 + (v j) ^ 2)) =
          2 * (g : ℝ) * ∑ i, (v i) ^ 2 := by
        simp only [Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      have hterm (i j : Fin g) : ε * ((v i) ^ 2 + (v j) ^ 2) / 2 =
          (ε / 2) * ((v i) ^ 2 + (v j) ^ 2) := by ring
      simp_rw [hterm, ← Finset.mul_sum]
      rw [hsum]
      ring

/-- Entrywise convergence to a coercive block supplies one fixed positive
lower bound on all sufficiently close fibres. The genus-zero case does
not require choosing an eigenvalue of an empty matrix. -/
theorem finitePeriod_eventually_coercive {α : Type*} (l : Filter α) (g : ℕ)
    (A : α → Fin g → Fin g → ℝ) (A0 : Fin g → Fin g → ℝ)
    (c0 : ℝ) (hc0 : 0 < c0)
    (h0 : ∀ v : Fin g → ℝ,
      c0 * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, A0 i j * v i * v j)
    (hlim : ∀ i j, Tendsto (fun t => A t i j) l (𝓝 (A0 i j))) :
    ∀ᶠ t in l, ∀ v : Fin g → ℝ,
      (c0 / 2) * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, A t i j * v i * v j := by
  let ε : ℝ := c0 / (2 * ((g : ℝ) + 1))
  have hg : 0 ≤ (g : ℝ) := Nat.cast_nonneg g
  have hε : 0 < ε := div_pos hc0 (by positivity)
  have hεg : ε * (g : ℝ) ≤ c0 / 2 := by
    have hden : 0 < 2 * ((g : ℝ) + 1) := by positivity
    have heq : ε * (2 * ((g : ℝ) + 1)) = c0 := by
      exact div_mul_cancel₀ c0 (ne_of_gt hden)
    nlinarith [hε.le]
  have hnear : ∀ᶠ t in l, ∀ i j, |A0 i j - A t i j| ≤ ε := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hz : Tendsto (fun t => |A0 i j - A t i j|) l (𝓝 0) := by
      have hc : Tendsto (fun _ : α => A0 i j) l (𝓝 (A0 i j)) := tendsto_const_nhds
      simpa only [sub_self, abs_zero] using (hc.sub (hlim i j)).abs
    exact (hz.eventually (gt_mem_nhds hε)).mono (fun _ h => h.le)
  filter_upwards [hnear] with t ht
  intro v
  have hpert := finiteQuadratic_perturbation_bound g (A t) A0 ε hε.le ht v
  have hsum : 0 ≤ ∑ i, (v i) ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  have hhalf := mul_le_mul_of_nonneg_right hεg hsum
  have heq : (∑ i, ∑ j, (A0 i j - A t i j) * v i * v j) =
      (∑ i, ∑ j, A0 i j * v i * v j) -
        ∑ i, ∑ j, A t i j * v i * v j := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [heq] at hpert
  linarith [h0 v]

/-- The one-node theta limit needs only convergence of the transverse
entries to a fixed coercive block. The uniform family bound is produced,
rather than supplied as an independent hypothesis. -/
theorem finiteTheta_one_node_of_convergent_schur {α : Type*} (l : Filter α) (g : ℕ)
    (Q : α → ℤ → (Fin g → ℤ) → ℂ) (Q0 : (Fin g → ℤ) → ℂ)
    (A : α → Fin g → Fin g → ℝ) (A0 : Fin g → Fin g → ℝ)
    (d : α → Fin g → ℝ) (κ : α → ℝ) (c0 : ℝ) (hc0 : 0 < c0)
    (hκ : Tendsto κ l atTop)
    (hA0 : ∀ v : Fin g → ℝ,
      c0 * (∑ i, (v i) ^ 2) ≤ ∑ i, ∑ j, A0 i j * v i * v j)
    (hAlim : ∀ i j, Tendsto (fun t => A t i j) l (𝓝 (A0 i j)))
    (hIm : ∀ᶠ t in l, ∀ n m,
      (Q t n m).im = fullBlockQuadratic Finset.univ (A t)
        (fun i => (m i : ℝ)) (d t) (κ t) (n : ℝ))
    (hzero : ∀ m, Tendsto (fun t => Q t 0 m) l (𝓝 (Q0 m))) :
    Tendsto
      (fun t => ∑' p : ℤ × (Fin g → ℤ), finiteThetaTerm g (Q t p.1) p.2)
      l (𝓝 (∑' m : Fin g → ℤ, finiteThetaTerm g Q0 m)) := by
  exact finiteTheta_one_node_of_schur l g Q Q0 A d κ (c0 / 2)
    (div_pos hc0 (by norm_num)) hκ
    (finitePeriod_eventually_coercive l g A A0 c0 hc0 hA0 hAlim) hIm hzero

end ArithCoh.Jorgenson.ForwardThetaGaussian
