module

public import RequestProject.Theta.Analytic.QuasiPeriodic

/-!
# Theta functions with characteristics and their parity (milestone T1)

* `thetaChar_zero_zero`: θ[0,0] = θ;
* `thetaChar_eq_shift`: for symmetric Ω,
  θ[α,β](z) = exp(πi αᵀΩα + 2πi αᵀ(z+β)) · θ(z + Ωα + β);
* `thetaChar_add_int_left`, `thetaChar_add_int_right`: integer shifts of the characteristic;
* `thetaChar_neg_half`: for α = e/2, β = e'/2 with e, e' ∈ ℤ^ι,
  θ[α,β](-z) = exp(-πi Σ eᵢe'ᵢ) θ[α,β](z);
* `HalfChar.theta_neg`: θ[ε/2,ε'/2](-z) = (-1)^(ε·ε') θ[ε/2,ε'/2](z), hence
  `HalfChar.theta_neg_of_even` and `HalfChar.theta_zero_of_odd`.
-/

@[expose] public noncomputable section

open Complex Matrix
open scoped Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι]

theorem realVec_zero : realVec (0 : ι → ℝ) = 0 := by
  ext i; simp [realVec]

theorem realVec_add (a b : ι → ℝ) : realVec (a + b) = realVec a + realVec b := by
  ext i; simp [realVec]

/-- θ[0,0] = θ. -/
theorem thetaChar_zero_zero (Ω : Matrix ι ι ℂ) (z : ι → ℂ) :
    thetaChar 0 0 Ω z = riemannTheta Ω z := by
  simp only [thetaChar, riemannTheta, thetaTerm_eq, realVec_zero, add_zero]

/-- **Characteristics vs. θ**: for symmetric Ω,
`θ[α,β](z) = exp(πi αᵀΩα + 2πi αᵀ(z+β)) · θ(z + Ωα + β)`. -/
theorem thetaChar_eq_shift {Ω : Matrix ι ι ℂ} (hΩ : Ω.IsSymm) (α β : ι → ℝ) (z : ι → ℂ) :
    thetaChar α β Ω z =
      cexp (π * I * thetaQuad Ω (realVec α) + 2 * π * I * thetaPair (realVec α) (z + realVec β)) *
        riemannTheta Ω (z + Ω *ᵥ realVec α + realVec β) := by
  rw [thetaChar, riemannTheta, ← tsum_mul_left]
  congr 1
  funext n
  rw [thetaTerm_eq, ← Complex.exp_add, thetaQuad_add hΩ]
  simp only [thetaPair_add_left, thetaPair_add_right]
  congr 1
  ring

/-- Shifting α by an integer vector does not change θ[α,β]. -/
theorem thetaChar_add_int_left (α β : ι → ℝ) (m : ι → ℤ) (Ω : Matrix ι ι ℂ) (z : ι → ℂ) :
    thetaChar (α + fun i => (m i : ℝ)) β Ω z = thetaChar α β Ω z := by
  have h : ∀ n : ι → ℤ, intVec n + realVec (α + fun i => (m i : ℝ)) =
      intVec (n + m) + realVec α := fun n => by
    ext i; simp [intVec, realVec]; ring
  simp only [thetaChar, h]
  exact (Equiv.addRight m).tsum_eq
    (fun n => cexp (π * I * thetaQuad Ω (intVec n + realVec α) +
      2 * π * I * thetaPair (intVec n + realVec α) (z + realVec β)))

/-- Shifting β by an integer vector multiplies θ[α,β] by `exp(2πi αᵀm)`. -/
theorem thetaChar_add_int_right (α β : ι → ℝ) (m : ι → ℤ) (Ω : Matrix ι ι ℂ) (z : ι → ℂ) :
    thetaChar α (β + fun i => (m i : ℝ)) Ω z =
      cexp (2 * π * I * thetaPair (realVec α) (intVec m)) * thetaChar α β Ω z := by
  rw [thetaChar, thetaChar, ← tsum_mul_left]
  congr 1
  funext n
  have hb : realVec (β + fun i => (m i : ℝ)) = realVec β + intVec m := by
    ext i; simp [realVec, intVec]
  rw [hb, ← add_assoc, thetaPair_add_right (intVec n + realVec α) (z + realVec β),
    thetaPair_add_left (intVec n) (realVec α) (intVec m), thetaPair_intVec, ← Complex.exp_add]
  have : π * I * thetaQuad Ω (intVec n + realVec α) +
      2 * π * I * (thetaPair (intVec n + realVec α) (z + realVec β) +
        (((∑ i, n i * m i : ℤ) : ℂ) + thetaPair (realVec α) (intVec m))) =
      (2 * π * I * thetaPair (realVec α) (intVec m) + (π * I * thetaQuad Ω (intVec n + realVec α) +
        2 * π * I * thetaPair (intVec n + realVec α) (z + realVec β))) +
        ((∑ i, n i * m i : ℤ) : ℂ) * (2 * π * I) := by ring
  rw [this, Complex.exp_add _ (((∑ i, n i * m i : ℤ) : ℂ) * (2 * π * I)),
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Parity for half-integral characteristics**: for `α = e/2`, `β = e'/2` with
`e, e' ∈ ℤ^ι`, `θ[α,β](-z) = exp(-πi Σ eᵢ e'ᵢ) θ[α,β](z)`. -/
theorem thetaChar_neg_half (e e' : ι → ℤ) (Ω : Matrix ι ι ℂ) (z : ι → ℂ) :
    thetaChar (fun i => (e i : ℝ) / 2) (fun i => (e' i : ℝ) / 2) Ω (-z) =
      cexp (-π * I * ((∑ i, e i * e' i : ℤ) : ℂ)) *
        thetaChar (fun i => (e i : ℝ) / 2) (fun i => (e' i : ℝ) / 2) Ω z := by
  set α : ι → ℝ := fun i => (e i : ℝ) / 2 with hα
  set β : ι → ℝ := fun i => (e' i : ℝ) / 2 with hβ
  let eqv : (ι → ℤ) ≃ (ι → ℤ) := (Equiv.neg (ι → ℤ)).trans (Equiv.subRight e)
  have heqv : ∀ m, eqv m = -m - e := fun m => rfl
  have hvec : ∀ m : ι → ℤ, intVec (eqv m) + realVec α = -(intVec m + realVec α) := by
    intro m
    ext i
    simp only [heqv, intVec, realVec, hα, Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
    push_cast
    ring
  have hwb : ∀ m : ι → ℤ, 4 * thetaPair (intVec m + realVec α) (realVec β) =
      2 * ((∑ i, m i * e' i : ℤ) : ℂ) + ((∑ i, e i * e' i : ℤ) : ℂ) := by
    intro m
    simp only [thetaPair, intVec, realVec, hα, hβ, Pi.add_apply]
    push_cast
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have key : ∀ m : ι → ℤ,
      cexp (π * I * thetaQuad Ω (intVec (eqv m) + realVec α) +
        2 * π * I * thetaPair (intVec (eqv m) + realVec α) (-z + realVec β)) =
      cexp (-π * I * ((∑ i, e i * e' i : ℤ) : ℂ)) *
        cexp (π * I * thetaQuad Ω (intVec m + realVec α) +
          2 * π * I * thetaPair (intVec m + realVec α) (z + realVec β)) := by
    intro m
    rw [hvec, thetaQuad_neg, thetaPair_neg_left, thetaPair_add_right, thetaPair_neg_right,
      thetaPair_add_right]
    have h4 := hwb m
    have : π * I * thetaQuad Ω (intVec m + realVec α) +
        2 * π * I * -(-thetaPair (intVec m + realVec α) z +
          thetaPair (intVec m + realVec α) (realVec β)) =
        (-π * I * ((∑ i, e i * e' i : ℤ) : ℂ) + (π * I * thetaQuad Ω (intVec m + realVec α) +
          2 * π * I * (thetaPair (intVec m + realVec α) z +
            thetaPair (intVec m + realVec α) (realVec β)))) +
          ((-∑ i, m i * e' i : ℤ) : ℂ) * (2 * π * I) := by
      rw [Int.cast_neg]
      linear_combination (-π * I) * h4
    rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
  calc thetaChar α β Ω (-z)
      = ∑' m, cexp (π * I * thetaQuad Ω (intVec (eqv m) + realVec α) +
          2 * π * I * thetaPair (intVec (eqv m) + realVec α) (-z + realVec β)) :=
        (eqv.tsum_eq (fun n => cexp (π * I * thetaQuad Ω (intVec n + realVec α) +
          2 * π * I * thetaPair (intVec n + realVec α) (-z + realVec β)))).symm
    _ = ∑' m, cexp (-π * I * ((∑ i, e i * e' i : ℤ) : ℂ)) *
        cexp (π * I * thetaQuad Ω (intVec m + realVec α) +
          2 * π * I * thetaPair (intVec m + realVec α) (z + realVec β)) := by
        simp only [key]
    _ = _ := tsum_mul_left

/-! ### Half-integral characteristics -/

/-- `ε·ε'` read in `ℤ/2`. -/
theorem HalfChar.dot_cast (c : HalfChar ι) : (c.dot : ZMod 2) = ∑ i, c.1 i * c.2 i := by
  simp [HalfChar.dot, ZMod.natCast_val]

theorem HalfChar.odd_dot_iff (c : HalfChar ι) : Odd c.dot ↔ ∑ i, c.1 i * c.2 i = 1 := by
  rw [← ZMod.natCast_eq_one_iff_odd, HalfChar.dot_cast]

/-- The zero characteristic gives θ. -/
theorem HalfChar.theta_zero (Ω : Matrix ι ι ℂ) (z : ι → ℂ) :
    (0 : HalfChar ι).theta Ω z = riemannTheta Ω z := by
  have h : (fun i : ι => (((0 : HalfChar ι).1 i).val : ℝ) / 2) = 0 := by
    funext i; simp
  have h' : (fun i : ι => (((0 : HalfChar ι).2 i).val : ℝ) / 2) = 0 := by
    funext i; simp
  rw [HalfChar.theta, h, h', thetaChar_zero_zero]

/-- **Parity of θ[ε/2, ε'/2]**: `θ[ε,ε'](-z) = (-1)^(ε·ε') θ[ε,ε'](z)`. -/
theorem HalfChar.theta_neg (c : HalfChar ι) (Ω : Matrix ι ι ℂ) (z : ι → ℂ) :
    c.theta Ω (-z) = (-1) ^ c.dot * c.theta Ω z := by
  have h1 : (fun i => ((c.1 i).val : ℝ) / 2) = fun i => ((((c.1 i).val : ℤ)) : ℝ) / 2 := by
    funext i; push_cast; rfl
  have h2 : (fun i => ((c.2 i).val : ℝ) / 2) = fun i => ((((c.2 i).val : ℤ)) : ℝ) / 2 := by
    funext i; push_cast; rfl
  rw [HalfChar.theta, HalfChar.theta, h1, h2, thetaChar_neg_half]
  congr 1
  have hk : ((∑ i, ((c.1 i).val : ℤ) * ((c.2 i).val : ℤ) : ℤ) : ℂ) = (c.dot : ℂ) := by
    simp [HalfChar.dot]
  rw [hk, mul_comm, Complex.exp_nat_mul]
  congr 1
  rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

/-- Even characteristics give even theta functions. -/
theorem HalfChar.theta_neg_of_even (c : HalfChar ι) (h : Even c.dot) (Ω : Matrix ι ι ℂ)
    (z : ι → ℂ) : c.theta Ω (-z) = c.theta Ω z := by
  rw [c.theta_neg, h.neg_one_pow, one_mul]

/-- Odd characteristics give odd theta functions. -/
theorem HalfChar.theta_neg_of_odd (c : HalfChar ι) (h : Odd c.dot) (Ω : Matrix ι ι ℂ)
    (z : ι → ℂ) : c.theta Ω (-z) = -c.theta Ω z := by
  rw [c.theta_neg, h.neg_one_pow, neg_one_mul]

/-- **Odd theta constants vanish**: θ[ε,ε'](0) = 0 when ε·ε' is odd. -/
theorem HalfChar.theta_zero_of_odd (c : HalfChar ι) (h : Odd c.dot) (Ω : Matrix ι ι ℂ) :
    c.theta Ω 0 = 0 := by
  have := c.theta_neg_of_odd h Ω 0
  rw [neg_zero] at this
  linear_combination this / 2

end ArithCoh.Theta
