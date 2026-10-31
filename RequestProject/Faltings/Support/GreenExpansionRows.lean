module

public import RequestProject.Faltings.Support.GreenExpansionPoisson
public import Mathlib.NumberTheory.ZetaValues

/-!
# The rows of the printed Green expansion (row E07 support)

For `τ = a + ib` (`b > 0`), real `s, t`, the printed summand is
`T(m, n) = b e^{-2πi(ms + nt)} / (2π |n - mτ|²)` (`faltingsGreenTerm`; it is `0` at `m = n = 0`
because Lean's division by `0` is `0`). We compute the row sums `Σ_n T(m, n)`:

* `m = 0`, `0 ≤ t ≤ 1`: `Σ_n T(0, n) = πb (t² - t + 1/6)` (`faltingsGreenTerm_hasSum_row_zero`);
* `m = ±K`, `K ≥ 1`, `0 ≤ t < 1`: `Σ_n T(K, n) + Σ_n T(-K, n) = (Re A + Re B)/K` with
  `A = W^K/(1 - q^K)`, `B = W^{-K} q^K/(1 - q^K)`, `W = e^{2πi(s + tτ)}`, `q = e^{2πiτ}`
  (`faltingsGreenTerm_row_pair`).
-/

@[expose] public noncomputable section

open Complex Filter Topology
open scoped Real ComplexConjugate

namespace ArithCoh.Faltings.Support

/-- The printed summand `b e^{-2πi(ms + nt)} / (2π |n - mτ|²)`. -/
def faltingsGreenTerm (τ : ℂ) (s t : ℝ) (m n : ℤ) : ℂ :=
  (τ.im : ℂ) * cexp (-(2 * π * I * ((m : ℂ) * (s : ℂ) + (n : ℂ) * (t : ℂ)))) /
    (2 * π * ((‖(n : ℂ) - (m : ℂ) * τ‖ ^ 2 : ℝ) : ℂ))

theorem faltingsGreen_norm_sq_sub (τ : ℂ) (m n : ℤ) :
    ‖(n : ℂ) - (m : ℂ) * τ‖ ^ 2 = ((n : ℝ) - m * τ.re) ^ 2 + (m * τ.im) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  ring

/-- **Row `m = 0`**: `Σ_n b e^{-2πint}/(2πn²) = πb B₂(t)` for `0 ≤ t ≤ 1`. -/
theorem faltingsGreenTerm_hasSum_row_zero (τ : ℂ) (s : ℝ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasSum (fun n : ℤ => faltingsGreenTerm τ s t 0 n)
      ((π * τ.im * (t ^ 2 - t + 1 / 6) : ℝ) : ℂ) := by
  have h := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2) le_rfl ht
  rw [← (Equiv.neg ℤ).hasSum_iff] at h
  have h2 := h.mul_left ((τ.im : ℂ) / (2 * π))
  convert h2 using 1
  · funext n
    simp only [faltingsGreenTerm, Function.comp_apply, Equiv.neg_apply, Int.cast_zero, zero_mul,
      zero_add, sub_zero, Int.cast_neg, fourier_coe_apply]
    rw [Complex.sq_norm, Complex.normSq_intCast]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    push_cast
    field_simp
  · rw [bernoulliFun_two]
    push_cast
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    ring_nf
    rw [Complex.I_sq]
    norm_num
    ring

/-- **Row `m = -K`** (`K = k + 1`): its sum, via the Poisson row. -/
theorem faltingsGreenTerm_hasSum_row_neg {τ : ℂ} (hτ : 0 < τ.im) (s : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (k : ℕ) :
    HasSum (fun n : ℤ => faltingsGreenTerm τ s t (-((k : ℤ) + 1)) n)
      (cexp (2 * π * I * ((k : ℂ) + 1) * s) / (2 * ((k : ℂ) + 1)) *
        (cexp ((2 * π * I * (((k + 1) * τ.re : ℝ) : ℂ) - 2 * π * (((k + 1) * τ.im : ℝ) : ℂ)) * t) /
            (1 - cexp (2 * π * I * (((k + 1) * τ.re : ℝ) : ℂ) -
              2 * π * (((k + 1) * τ.im : ℝ) : ℂ))) +
          cexp ((2 * π * I * (((k + 1) * τ.re : ℝ) : ℂ) + 2 * π * (((k + 1) * τ.im : ℝ) : ℂ)) * t) *
            cexp (-(2 * π * I * (((k + 1) * τ.re : ℝ) : ℂ) + 2 * π * (((k + 1) * τ.im : ℝ) : ℂ))) /
            (1 - cexp (-(2 * π * I * (((k + 1) * τ.re : ℝ) : ℂ) +
              2 * π * (((k + 1) * τ.im : ℝ) : ℂ)))))) := by
  have hK : (0 : ℝ) < k + 1 := by positivity
  have hc : (0 : ℝ) < (k + 1) * τ.im := mul_pos hK hτ
  have hP := faltingsGreen_hasSum_poisson_row ((k + 1) * τ.re) hc ht0 ht1
  rw [← (Equiv.neg ℤ).hasSum_iff] at hP
  have h2 := hP.mul_left ((τ.im : ℂ) / (2 * π) * cexp (2 * π * I * ((k : ℂ) + 1) * s))
  convert h2 using 1
  · funext n
    simp only [faltingsGreenTerm, Function.comp_apply, Equiv.neg_apply]
    rw [faltingsGreen_norm_sq_sub]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hd : (0 : ℝ) < ((((-n : ℤ) : ℝ) - (k + 1) * τ.re) ^ 2 + ((k + 1) * τ.im) ^ 2) := by
      positivity
    have hd' : (((((-n : ℤ) : ℝ) - (k + 1) * τ.re) ^ 2 + ((k + 1) * τ.im) ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast hd.ne'
    have hsq : ((((n : ℝ) - ((-((k : ℤ) + 1) : ℤ) : ℝ) * τ.re) ^ 2 +
        (((-((k : ℤ) + 1) : ℤ) : ℝ) * τ.im) ^ 2 : ℝ) : ℂ) =
        (((((-n : ℤ) : ℝ) - (k + 1) * τ.re) ^ 2 + ((k + 1) * τ.im) ^ 2 : ℝ) : ℂ) := by
      congr 1; push_cast; ring
    rw [hsq]
    rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]
    rw [show cexp (-(2 * π * I * (((-((k : ℤ) + 1) : ℤ) : ℂ) * s + (n : ℂ) * t))) =
      cexp (2 * π * I * ((k : ℂ) + 1) * s) * cexp (2 * π * I * ((-n : ℤ) : ℂ) * t) by
        rw [← Complex.exp_add]; congr 1; push_cast; ring]
    field_simp
  · have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hb : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
    have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
    push_cast
    field_simp

/-- `T(K, n) = conj T(-K, -n)`. -/
theorem faltingsGreenTerm_conj_neg (τ : ℂ) (s t : ℝ) (m n : ℤ) :
    conj (faltingsGreenTerm τ s t (-m) (-n)) = faltingsGreenTerm τ s t m n := by
  unfold faltingsGreenTerm
  rw [faltingsGreen_norm_sq_sub, faltingsGreen_norm_sq_sub, map_div₀, map_mul, map_mul, map_mul,
    ← Complex.exp_conj]
  simp only [Complex.conj_ofReal, map_ofNat]
  congr 1
  · congr 2
    simp only [map_neg, map_mul, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      map_intCast]
    push_cast; ring
  · congr 2; push_cast; ring

/-- **The `±K` row pair**: `Σ_n T(K, n) + Σ_n T(-K, n) = (Re A + Re B)/K`. -/
theorem faltingsGreenTerm_row_pair {τ : ℂ} (hτ : 0 < τ.im) (s : ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) (k : ℕ) :
    HasSum (fun n : ℤ => faltingsGreenTerm τ s t ((k : ℤ) + 1) n +
        faltingsGreenTerm τ s t (-((k : ℤ) + 1)) n)
      ((((cexp (2 * π * I * ((s : ℂ) + t * τ)) ^ (k + 1) /
            (1 - cexp (2 * π * I * τ) ^ (k + 1))).re +
          (cexp (-(2 * π * I * ((s : ℂ) + t * τ))) ^ (k + 1) * cexp (2 * π * I * τ) ^ (k + 1) /
            (1 - cexp (2 * π * I * τ) ^ (k + 1))).re) / (k + 1) : ℝ) : ℂ) := by
  have hneg := faltingsGreenTerm_hasSum_row_neg hτ s ht0 ht1 k
  set R := cexp (2 * π * I * ((k : ℂ) + 1) * s) / (2 * ((k : ℂ) + 1)) *
        (cexp ((2 * π * I * (((k + 1) * τ.re : ℝ) : ℂ) - 2 * π * (((k + 1) * τ.im : ℝ) : ℂ)) * t) /
            (1 - cexp (2 * π * I * (((k + 1) * τ.re : ℝ) : ℂ) -
              2 * π * (((k + 1) * τ.im : ℝ) : ℂ))) +
          cexp ((2 * π * I * (((k + 1) * τ.re : ℝ) : ℂ) + 2 * π * (((k + 1) * τ.im : ℝ) : ℂ)) * t) *
            cexp (-(2 * π * I * (((k + 1) * τ.re : ℝ) : ℂ) + 2 * π * (((k + 1) * τ.im : ℝ) : ℂ))) /
            (1 - cexp (-(2 * π * I * (((k + 1) * τ.re : ℝ) : ℂ) +
              2 * π * (((k + 1) * τ.im : ℝ) : ℂ))))) with hR
  have hpos : HasSum (fun n : ℤ => faltingsGreenTerm τ s t ((k : ℤ) + 1) n) (conj R) := by
    have h1 := (Equiv.neg ℤ).hasSum_iff.2 hneg
    have h2 := Complex.hasSum_conj'.2 h1
    convert h2 using 1
    funext n
    simp only [Function.comp_apply, Equiv.neg_apply]
    exact (faltingsGreenTerm_conj_neg τ s t _ n).symm
  convert hpos.add hneg using 1
  have hτab : τ = (τ.re : ℂ) + τ.im * I := (Complex.re_add_im τ).symm
  have hcj : conj τ = (τ.re : ℂ) - τ.im * I := by
    conv_lhs => rw [hτab]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  have hX : cexp (2 * π * I * ((k : ℂ) + 1) * s) *
      (cexp ((2 * π * I * (((k + 1) * τ.re : ℝ) : ℂ) - 2 * π * (((k + 1) * τ.im : ℝ) : ℂ)) * t) /
        (1 - cexp (2 * π * I * (((k + 1) * τ.re : ℝ) : ℂ) -
          2 * π * (((k + 1) * τ.im : ℝ) : ℂ)))) =
      cexp (2 * π * I * ((s : ℂ) + t * τ)) ^ (k + 1) / (1 - cexp (2 * π * I * τ) ^ (k + 1)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← mul_div_assoc, ← Complex.exp_add]
    congr 1
    · congr 1
      conv_rhs => rw [hτab]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    · congr 2
      conv_rhs => rw [hτab]
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
  have hY : cexp (2 * π * I * ((k : ℂ) + 1) * s) *
      (cexp ((2 * π * I * (((k + 1) * τ.re : ℝ) : ℂ) + 2 * π * (((k + 1) * τ.im : ℝ) : ℂ)) * t) *
        cexp (-(2 * π * I * (((k + 1) * τ.re : ℝ) : ℂ) + 2 * π * (((k + 1) * τ.im : ℝ) : ℂ))) /
        (1 - cexp (-(2 * π * I * (((k + 1) * τ.re : ℝ) : ℂ) +
          2 * π * (((k + 1) * τ.im : ℝ) : ℂ))))) =
      conj (cexp (-(2 * π * I * ((s : ℂ) + t * τ))) ^ (k + 1) * cexp (2 * π * I * τ) ^ (k + 1) /
        (1 - cexp (2 * π * I * τ) ^ (k + 1))) := by
    rw [map_div₀, map_mul, map_sub, map_one, map_pow, map_pow, ← Complex.exp_conj,
      ← Complex.exp_conj, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← mul_div_assoc,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    simp only [map_neg, map_mul, map_add, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    rw [hcj]
    congr 1
    · congr 1
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
    · congr 2
      push_cast
      ring_nf
      rw [Complex.I_sq]
      ring
  have hR' : R = (cexp (2 * π * I * (s + t * τ)) ^ (k + 1) / (1 - cexp (2 * π * I * τ) ^ (k + 1)) +
      conj (cexp (-(2 * π * I * ((s : ℂ) + t * τ))) ^ (k + 1) * cexp (2 * π * I * τ) ^ (k + 1) /
        (1 - cexp (2 * π * I * τ) ^ (k + 1)))) / (((2 * (k + 1) : ℝ)) : ℂ) := by
    rw [← hX, ← hY, hR]
    push_cast
    ring
  rw [add_comm (conj R), Complex.add_conj, hR', Complex.div_ofReal_re, Complex.add_re,
    Complex.conj_re]
  push_cast
  have hk1 : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
  field_simp

end ArithCoh.Faltings.Support
