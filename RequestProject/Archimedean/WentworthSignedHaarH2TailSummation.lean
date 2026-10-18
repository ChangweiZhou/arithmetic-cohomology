module

public import RequestProject.Archimedean.WentworthSignedHaarH2WeightedSummation
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# Original signed-Haar Fourier H²: small tail plus TWO exceptional modes

For a particular prescribed real Fourier mode n, the actual original
Dirichlet minimizers have a small L² tail away from the TWO signed
frequencies n and -n at a moving inner circle. Applying the uniform
three-circle multiplier bound to the WHOLE L² norm of that circle
would lose (b-s)^(-2) times a nonvanishing low-mode value.

The correct argument splits every finite sum into:
  A: k ∈ {n,-n}, at most two explicitly controlled frequencies;
  B: k ∉ {n,-n}, with a truly small ℓ² tail ε.

This module proves the exact finite-set inequality, the weighted
ℓ² membership, and the global second-Fourier-derivative norm estimate:

  || |D|² f ||² <=
     2 |n|^4 ||f||² + 2 (α² ε + β² ||h||²)

provided |k|² |f_k| <= α |g_k| + β |h_k| and
the signed-Fourier off-{n,-n} squared tail of g is ≤ ε.

The constant 2 is deliberately valid also for n=0, where the two
signed modes coincide; no unsupported multiplicity-one trick is used.

This is the missing quantitative finite-rank/ℓ² argument. It does
NOT assert that the original geometric minimizers already satisfy
uniform H² or that their normal traces converge: those use a
separate moving-radius geometric attachment.

Compiled 2026-10-15 with `lake env lean` (no errors).
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open scoped ENNReal Topology

/-- Off-two-mode tail and actual signed-Haar coefficient bounds imply
weighted ℓ² membership and a full H² norm bound, retaining the
finite-rank exceptional contribution explicitly. -/
theorem absD_second_mem_and_norm_sq_le_of_two_mode_tail
    (f : absDDomain) (g h : H)
    (n : ℤ) (α β ε : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hCoeff : ∀ k : ℤ,
      frequency k ^ 2 * ‖coeff f.val k‖ ≤
        α * ‖coeff g k‖ + β * ‖coeff h k‖)
    (hTail : ∀ (s : Finset ℤ),
      (∀ k ∈ s, k ≠ n ∧ k ≠ -n) →
        (∑ k ∈ s, ‖coeff g k‖ ^ 2) ≤ ε) :
    ∃ hf2 : absD f ∈ absDDomain,
      ‖absD ⟨absD f, hf2⟩‖ ^ 2 ≤
        2 * frequency n ^ 4 * ‖f.val‖ ^ 2 +
        2 * (α ^ 2 * ε + β ^ 2 * ‖h‖ ^ 2) := by
  classical
  let W : ℤ → ℝ := fun k =>
    ‖(frequency k : ℂ) * coeff (absD f) k‖ ^ 2
  have hWeighted (k : ℤ) :
      ‖(frequency k : ℂ) * coeff (absD f) k‖ =
        frequency k ^ 2 * ‖coeff f.val k‖ := by
    rw [coeff_absD, norm_mul, norm_mul]
    have hn : ‖((frequency k : ℝ) : ℂ)‖ = frequency k := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (frequency_nonneg k)]
    rw [hn]
    ring
  have hTerm (k : ℤ) :
      W k ≤ 2 * (α ^ 2 * ‖coeff g k‖ ^ 2 +
        β ^ 2 * ‖coeff h k‖ ^ 2) := by
    let X : ℝ := frequency k ^ 2 * ‖coeff f.val k‖
    let Y : ℝ := α * ‖coeff g k‖
    let Z : ℝ := β * ‖coeff h k‖
    have hX : 0 ≤ X := mul_nonneg (sq_nonneg _) (norm_nonneg _)
    have hY : 0 ≤ Y := mul_nonneg hα (norm_nonneg _)
    have hZ : 0 ≤ Z := mul_nonneg hβ (norm_nonneg _)
    have hSq : X ^ 2 ≤ (Y + Z) ^ 2 :=
      (sq_le_sq₀ hX (add_nonneg hY hZ)).mpr (hCoeff k)
    have hTwice : (Y + Z) ^ 2 ≤ 2 * (Y ^ 2 + Z ^ 2) := by
      nlinarith [sq_nonneg (Y - Z)]
    calc
      W k = X ^ 2 := by
        dsimp only [W]
        rw [hWeighted]
      _ ≤ (Y + Z) ^ 2 := hSq
      _ ≤ 2 * (Y ^ 2 + Z ^ 2) := hTwice
      _ = 2 * (α ^ 2 * ‖coeff g k‖ ^ 2 +
        β ^ 2 * ‖coeff h k‖ ^ 2) := by dsimp [Y, Z]; ring
  have hSingleLow (k : ℤ) (hk : k = n ∨ k = -n) :
      W k ≤ frequency n ^ 4 * ‖f.val‖ ^ 2 := by
    have hFreq : frequency k = frequency n := by
      rcases hk with hkn | hkm
      · rw [hkn]
      · rw [hkm, frequency_neg]
    have hOne :
        ‖coeff f.val k‖ ≤ ‖f.val‖ := by
      calc
        ‖coeff f.val k‖ = ‖(transform f.val) k‖ := rfl
        _ ≤ ‖transform f.val‖ :=
          lp.norm_apply_le_norm
            (by norm_num : (2 : ENNReal) ≠ 0) (transform f.val) k
        _ = ‖f.val‖ := transform.norm_map f.val
    have hOneSq :
        ‖coeff f.val k‖ ^ 2 ≤ ‖f.val‖ ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hOne
    calc
      W k = (frequency n ^ 2 * ‖coeff f.val k‖) ^ 2 := by
        dsimp only [W]
        rw [hWeighted, hFreq]
      _ = frequency n ^ 4 * ‖coeff f.val k‖ ^ 2 := by ring
      _ ≤ frequency n ^ 4 * ‖f.val‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hOneSq
          (pow_nonneg (frequency_nonneg n) 4)
  have hFinite (s : Finset ℤ) :
      (∑ k ∈ s, W k) ≤
        2 * frequency n ^ 4 * ‖f.val‖ ^ 2 +
        2 * (α ^ 2 * ε + β ^ 2 * ‖h‖ ^ 2) := by
    let lo : Finset ℤ := s.filter (fun k => k = n ∨ k = -n)
    let hi : Finset ℤ := s.filter (fun k => ¬(k = n ∨ k = -n))
    have hLoSubset : lo ⊆ ({n, -n} : Finset ℤ) := by
      intro k hk
      have hkm := (Finset.mem_filter.mp hk).2
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hkm
    have hLoCard : (lo.card : ℝ) ≤ 2 := by
      have hc := Finset.card_le_card hLoSubset
      have hcard : ({n, -n} : Finset ℤ).card ≤ 2 :=
        Finset.card_le_two
      exact_mod_cast hc.trans hcard
    have hLo :
        (∑ k ∈ lo, W k) ≤
          2 * frequency n ^ 4 * ‖f.val‖ ^ 2 := by
      calc
        (∑ k ∈ lo, W k) ≤
          ∑ k ∈ lo, frequency n ^ 4 * ‖f.val‖ ^ 2 := by
            apply Finset.sum_le_sum
            intro k hk
            exact hSingleLow k (Finset.mem_filter.mp hk).2
        _ = (lo.card : ℝ) *
          (frequency n ^ 4 * ‖f.val‖ ^ 2) := by simp
        _ ≤ 2 * (frequency n ^ 4 * ‖f.val‖ ^ 2) :=
          mul_le_mul_of_nonneg_right hLoCard
            (mul_nonneg (pow_nonneg (frequency_nonneg n) 4)
              (sq_nonneg _))
        _ = 2 * frequency n ^ 4 * ‖f.val‖ ^ 2 := by ring
    have hOff (k : ℤ) (hk : k ∈ hi) :
        k ≠ n ∧ k ≠ -n := by
      have hh := (Finset.mem_filter.mp hk).2
      exact ⟨fun hn => hh (Or.inl hn), fun hn => hh (Or.inr hn)⟩
    have hG :
        (∑ k ∈ hi, ‖coeff g k‖ ^ 2) ≤ ε :=
      hTail hi hOff
    have hH :
        (∑ k ∈ hi, ‖coeff h k‖ ^ 2) ≤ ‖h‖ ^ 2 := by
      have ht := lp.sum_rpow_le_norm_rpow
        (by norm_num : 0 < (2 : ENNReal).toReal) (transform h) hi
      simpa only [show (2 : ENNReal).toReal = 2 by norm_num,
        transform.norm_map, Real.rpow_two, coeff] using ht
    have hHi :
        (∑ k ∈ hi, W k) ≤
          2 * (α ^ 2 * ε + β ^ 2 * ‖h‖ ^ 2) := by
      calc
        (∑ k ∈ hi, W k) ≤
          ∑ k ∈ hi, 2 * (α ^ 2 * ‖coeff g k‖ ^ 2 +
            β ^ 2 * ‖coeff h k‖ ^ 2) := by
              apply Finset.sum_le_sum
              intro k _
              exact hTerm k
        _ = 2 * (α ^ 2 * (∑ k ∈ hi, ‖coeff g k‖ ^ 2) +
            β ^ 2 * (∑ k ∈ hi, ‖coeff h k‖ ^ 2)) := by
              rw [Finset.mul_sum, Finset.mul_sum,
                ← Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ 2 * (α ^ 2 * ε + β ^ 2 * ‖h‖ ^ 2) := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
              exact add_le_add
                (mul_le_mul_of_nonneg_left hG (sq_nonneg α))
                (mul_le_mul_of_nonneg_left hH (sq_nonneg β))
    have hSplit :
        (∑ k ∈ s, W k) =
          (∑ k ∈ lo, W k) + (∑ k ∈ hi, W k) := by
      simpa only [lo, hi] using
        (Finset.sum_filter_add_sum_filter_not
          s (fun k : ℤ => k = n ∨ k = -n) W).symm
    rw [hSplit]
    exact add_le_add hLo hHi
  have hf2 : absD f ∈ absDDomain := by
    change Memℓp (fun k : ℤ =>
      (frequency k : ℂ) * coeff (absD f) k) (2 : ENNReal)
    apply memℓp_gen' (C :=
        2 * frequency n ^ 4 * ‖f.val‖ ^ 2 +
        2 * (α ^ 2 * ε + β ^ 2 * ‖h‖ ^ 2))
    intro s
    simpa only [W, show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_two] using
      hFinite s
  have hSummable :
      Summable (fun k : ℤ => W k) := by
    have hm : Memℓp (fun k : ℤ =>
      (frequency k : ℂ) * coeff (absD f) k) (2 : ENNReal) := hf2
    have hs := (memℓp_gen_iff
      (p := (2 : ENNReal)) (by norm_num : 0 < (2 : ENNReal).toReal)).mp hm
    simpa only [W, show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_two] using hs
  have hNorm :
      ‖absD ⟨absD f, hf2⟩‖ ^ 2 =
        ∑' k : ℤ, W k := by
    rw [norm_sq_eq]
    apply tsum_congr
    intro k
    dsimp only [W]
    rw [coeff_absD]
  refine ⟨hf2, ?_⟩
  rw [hNorm]
  exact hSummable.tsum_le_of_sum_le hFinite

end ArithCoh.Archimedean.WentworthCircle
end
