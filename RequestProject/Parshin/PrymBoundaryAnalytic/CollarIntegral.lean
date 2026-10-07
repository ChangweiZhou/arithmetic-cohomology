import RequestProject.Parshin.PrymBoundaryAnalytic.CollarFourier

set_option autoImplicit false
set_option maxHeartbeats 1000000

noncomputable section
open scoped BigOperators
open MeasureTheory

namespace ArithCoh.Parshin.PrymBoundaryAnalytic

/-- Residue, positive, and negative Laurent frequencies are all distinct. -/
def collarFrequency {N : ℕ} : Option (Fin N ⊕ Fin N) → ℤ
  | none => 0
  | some (Sum.inl n) => n.val + 1
  | some (Sum.inr n) => -(n.val + 1)

theorem collarFrequency_injective {N : ℕ} :
    Function.Injective (@collarFrequency N) := by
  intro i j h
  cases i <;> cases j
  · rfl
  · rename_i v
    cases v <;> simp [collarFrequency] at h <;> omega
  · rename_i v
    cases v <;> simp [collarFrequency] at h <;> omega
  · rename_i i j
    cases i <;> cases j <;> simp only [collarFrequency] at h
    · congr 2
      apply Fin.ext
      omega
    · omega
    · omega
    · congr 2
      apply Fin.ext
      omega

/-- Coefficients of `(c+f(u)+g(v)) du/u` on `u=e^(x+iθ)`,
`v=e^(-s-x-iθ)`, so `uv=e^(-s)`. Both regular polynomials have zero constant term. -/
def collarCoefficient {N : ℕ} (c : ℂ) (f g : Fin N → ℂ) (s x : ℝ) :
    Option (Fin N ⊕ Fin N) → ℂ
  | none => c
  | some (Sum.inl n) => f n * (Real.exp ((n.val + 1) * x) : ℂ)
  | some (Sum.inr n) => g n * (Real.exp (-(n.val + 1) * (s + x)) : ℂ)

def collarPolynomial {N : ℕ} (c : ℂ) (f g : Fin N → ℂ) (s x θ : ℝ) : ℂ :=
  ∑ i : Option (Fin N ⊕ Fin N),
    collarCoefficient c f g s x i * angularMode (collarFrequency i) θ

/-- The genuine iterated polar-cylinder Gram integral. The Jacobian of
`du/u` with the usual `(i/2)` Hodge convention is `dx dθ`. -/
def collarGram {N : ℕ} (c d : ℂ) (f g F G : Fin N → ℂ) (s : ℝ) : ℂ :=
  ∫ x in (-s)..(0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
    collarPolynomial c f g s x θ * star (collarPolynomial d F G s x θ)

theorem collar_angular_gram {N : ℕ} (c d : ℂ) (f g F G : Fin N → ℂ) (s x : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      collarPolynomial c f g s x θ * star (collarPolynomial d F G s x θ)) =
      (2 * Real.pi : ℂ) *
        (c * star d +
          ∑ n : Fin N, (f n * star (F n)) * (Real.exp (2 * (n.val + 1) * x) : ℂ) +
          ∑ n : Fin N, (g n * star (G n)) *
            (Real.exp (-2 * (n.val + 1) * (s + x)) : ℂ)) := by
  unfold collarPolynomial
  rw [fourierFamily_gram_integral Finset.univ collarFrequency collarFrequency_injective]
  congr 1
  simp only [Fintype.sum_option, Fintype.sum_sum_type, collarCoefficient,
    Complex.star_def, map_mul, Complex.conj_ofReal]
  have he (a b : ℂ) (r : ℝ) :
      (a * (Real.exp r : ℂ)) * ((starRingEnd ℂ) b * (Real.exp r : ℂ)) =
        (a * (starRingEnd ℂ) b) * (Real.exp (2 * r) : ℂ) := by
    rw [show 2 * r = r + r by ring, Real.exp_add, Complex.ofReal_mul]
    ring
  simp_rw [he]
  simp only [mul_assoc, mul_neg, neg_mul, add_assoc]

theorem integral_exp_mul_real (a b k : ℝ) (hk : k ≠ 0) :
    (∫ x in a..b, Real.exp (k * x)) = (Real.exp (k * b) - Real.exp (k * a)) / k := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub]
  exact integral_exp_mul_complex (by exact_mod_cast hk)

theorem collar_positive_radial_integral (n : ℕ) (s : ℝ) :
    (∫ x in (-s)..(0 : ℝ), Real.exp (2 * (n + 1) * x)) =
      (1 - Real.exp (-2 * (n + 1) * s)) / (2 * (n + 1)) := by
  rw [integral_exp_mul_real _ _ _ (by positivity)]
  simp only [mul_zero, Real.exp_zero]
  rw [show 2 * ((n : ℝ) + 1) * (-s) = -2 * ((n : ℝ) + 1) * s by ring]

theorem collar_negative_radial_integral (n : ℕ) (s : ℝ) :
    (∫ x in (-s)..(0 : ℝ), Real.exp (-2 * (n + 1) * (s + x))) =
      (1 - Real.exp (-2 * (n + 1) * s)) / (2 * (n + 1)) := by
  have he : (fun x : ℝ => Real.exp (-2 * (n + 1) * (s + x))) =
      (fun x => Real.exp (2 * (n + 1) * (-s - x))) := by
    funext x
    congr 1
    ring
  rw [he]
  rw [intervalIntegral.integral_comp_sub_left
    (fun y : ℝ => Real.exp (2 * (n + 1) * y)) (-s)]
  simp only [sub_zero, sub_self]
  exact collar_positive_radial_integral n s

/-- Exact polar collar Gram calculation, including all cross terms. -/
theorem collarGram_exact {N : ℕ} (c d : ℂ) (f g F G : Fin N → ℂ) (s : ℝ) :
    collarGram c d f g F G s = (2 * Real.pi : ℂ) *
      ((s : ℂ) * (c * star d) +
        ∑ n : Fin N, (f n * star (F n)) *
          (((1 - Real.exp (-2 * (n.val + 1) * s)) / (2 * (n.val + 1)) : ℝ) : ℂ) +
        ∑ n : Fin N, (g n * star (G n)) *
          (((1 - Real.exp (-2 * (n.val + 1) * s)) / (2 * (n.val + 1)) : ℝ) : ℂ)) := by
  unfold collarGram
  simp_rw [collar_angular_gram]
  rw [intervalIntegral.integral_const_mul]
  have hc : IntervalIntegrable (fun _ : ℝ => c * star d) volume (-s) 0 :=
    intervalIntegrable_const
  have hf : IntervalIntegrable (fun x : ℝ => ∑ n : Fin N,
      (f n * star (F n)) * (Real.exp (2 * (n.val + 1) * x) : ℂ)) volume (-s) 0 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hg : IntervalIntegrable (fun x : ℝ => ∑ n : Fin N,
      (g n * star (G n)) * (Real.exp (-2 * (n.val + 1) * (s + x)) : ℂ)) volume (-s) 0 := by
    apply Continuous.intervalIntegrable
    fun_prop
  rw [intervalIntegral.integral_add (hc.add hf) hg, intervalIntegral.integral_add hc hf]
  rw [intervalIntegral.integral_const]
  simp only [zero_sub, neg_neg, Complex.real_smul]
  rw [intervalIntegral.integral_finset_sum, intervalIntegral.integral_finset_sum]
  · simp_rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      collar_positive_radial_integral, collar_negative_radial_integral]
  · intro n hn
    apply Continuous.intervalIntegrable
    fun_prop
  · intro n hn
    apply Continuous.intervalIntegrable
    fun_prop

/-- This energy is defined by integration of the squared absolute value. -/
def collarEnergy {N : ℕ} (c : ℂ) (f g : Fin N → ℂ) (s : ℝ) : ℝ :=
  ∫ x in (-s)..(0 : ℝ), ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Complex.normSq (collarPolynomial c f g s x θ)

theorem collarEnergy_eq_gram {N : ℕ} (c : ℂ) (f g : Fin N → ℂ) (s : ℝ) :
    (collarEnergy c f g s : ℂ) = collarGram c c f g f g s := by
  unfold collarEnergy collarGram
  rw [← intervalIntegral.integral_ofReal]
  congr 1
  funext x
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.star_def, Complex.mul_conj]

/-- Exact squared-norm integral: the logarithmic residue term and the two
regular ends of the collar. -/
theorem collarEnergy_exact {N : ℕ} (c : ℂ) (f g : Fin N → ℂ) (s : ℝ) :
    collarEnergy c f g s = 2 * Real.pi *
      (s * Complex.normSq c +
        ∑ n : Fin N, Complex.normSq (f n) *
          ((1 - Real.exp (-2 * (n.val + 1) * s)) / (2 * (n.val + 1))) +
        ∑ n : Fin N, Complex.normSq (g n) *
          ((1 - Real.exp (-2 * (n.val + 1) * s)) / (2 * (n.val + 1)))) := by
  apply Complex.ofReal_injective
  rw [collarEnergy_eq_gram, collarGram_exact]
  simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_sum, Complex.ofReal_ofNat]

end ArithCoh.Parshin.PrymBoundaryAnalytic
