module

public import RequestProject.Theta.Core.Theta

/-!
# Quasi-periodicity and evenness of the Riemann theta function (milestone T1)

* `riemannTheta_add_int`: θ(z + m) = θ(z) for `m ∈ ℤ^ι`;
* `riemannTheta_add_period`: for symmetric Ω,
  θ(z + Ωm) = exp(-πi mᵀΩm - 2πi mᵀz) θ(z);
* `riemannTheta_neg`: θ(-z) = θ(z).

These are identities of formal reindexings of the series; no summability is needed
(`tsum` of a non-summable family is `0` on both sides).
-/

@[expose] public noncomputable section

open Complex Matrix
open scoped Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι]

/-! ### Algebra of `thetaQuad` and `thetaPair` -/

theorem thetaPair_eq_dotProduct (u z : ι → ℂ) : thetaPair u z = u ⬝ᵥ z := rfl

theorem thetaQuad_eq_dotProduct (Ω : Matrix ι ι ℂ) (u : ι → ℂ) :
    thetaQuad Ω u = u ⬝ᵥ (Ω *ᵥ u) := by
  simp [thetaQuad, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

theorem thetaPair_add_left (u v z : ι → ℂ) :
    thetaPair (u + v) z = thetaPair u z + thetaPair v z := by
  simp only [thetaPair_eq_dotProduct, add_dotProduct]

theorem thetaPair_add_right (u z w : ι → ℂ) :
    thetaPair u (z + w) = thetaPair u z + thetaPair u w := by
  simp only [thetaPair_eq_dotProduct, dotProduct_add]

theorem thetaPair_neg_left (u z : ι → ℂ) : thetaPair (-u) z = -thetaPair u z := by
  simp only [thetaPair_eq_dotProduct, neg_dotProduct]

theorem thetaPair_neg_right (u z : ι → ℂ) : thetaPair u (-z) = -thetaPair u z := by
  simp only [thetaPair_eq_dotProduct, dotProduct_neg]

theorem thetaQuad_neg (Ω : Matrix ι ι ℂ) (u : ι → ℂ) : thetaQuad Ω (-u) = thetaQuad Ω u := by
  simp only [thetaQuad_eq_dotProduct, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]

/-- For symmetric Ω: `(u+v)ᵀΩ(u+v) = uᵀΩu + 2 uᵀΩv + vᵀΩv`. -/
theorem thetaQuad_add {Ω : Matrix ι ι ℂ} (hΩ : Ω.IsSymm) (u v : ι → ℂ) :
    thetaQuad Ω (u + v) = thetaQuad Ω u + 2 * thetaPair u (Ω *ᵥ v) + thetaQuad Ω v := by
  have hsym : v ⬝ᵥ (Ω *ᵥ u) = u ⬝ᵥ (Ω *ᵥ v) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hΩ.eq, dotProduct_comm]
  simp only [thetaQuad_eq_dotProduct, thetaPair_eq_dotProduct, mulVec_add, dotProduct_add,
    add_dotProduct, hsym]
  ring

theorem intVec_add (m n : ι → ℤ) : intVec (m + n) = intVec m + intVec n := by
  ext i; simp [intVec]

theorem intVec_neg (n : ι → ℤ) : intVec (-n) = -intVec n := by
  ext i; simp [intVec]

theorem intVec_zero : intVec (0 : ι → ℤ) = 0 := by
  ext i; simp [intVec]

/-- `exp(2πi k) = 1`-type cancellation: `thetaPair` of two integer vectors is an integer. -/
theorem thetaPair_intVec (n m : ι → ℤ) :
    thetaPair (intVec n) (intVec m) = ((∑ i, n i * m i : ℤ) : ℂ) := by
  simp [thetaPair, intVec]

/-! ### Periodicity in `ℤ^ι` -/

theorem thetaTerm_add_int (Ω : Matrix ι ι ℂ) (z : ι → ℂ) (m n : ι → ℤ) :
    thetaTerm Ω (z + intVec m) n = thetaTerm Ω z n := by
  rw [thetaTerm_eq, thetaTerm_eq, thetaPair_add_right, thetaPair_intVec]
  have : π * I * thetaQuad Ω (intVec n) +
      2 * π * I * (thetaPair (intVec n) z + ((∑ i, n i * m i : ℤ) : ℂ)) =
      (π * I * thetaQuad Ω (intVec n) + 2 * π * I * thetaPair (intVec n) z) +
        ((∑ i, n i * m i : ℤ) : ℂ) * (2 * π * I) := by ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Quasi-periodicity I**: θ(z + m) = θ(z) for `m ∈ ℤ^ι`. -/
theorem riemannTheta_add_int (Ω : Matrix ι ι ℂ) (z : ι → ℂ) (m : ι → ℤ) :
    riemannTheta Ω (z + intVec m) = riemannTheta Ω z := by
  simp only [riemannTheta, thetaTerm_add_int]

/-! ### Quasi-periodicity in `Ωℤ^ι` -/

theorem thetaTerm_add_period {Ω : Matrix ι ι ℂ} (hΩ : Ω.IsSymm) (z : ι → ℂ) (m n : ι → ℤ) :
    thetaTerm Ω (z + Ω *ᵥ intVec m) n =
      cexp (-π * I * thetaQuad Ω (intVec m) - 2 * π * I * thetaPair (intVec m) z) *
        thetaTerm Ω z (n + m) := by
  rw [thetaTerm_eq, thetaTerm_eq, ← Complex.exp_add, intVec_add, thetaQuad_add hΩ,
    thetaPair_add_right, thetaPair_add_left]
  congr 1
  ring

/-- **Quasi-periodicity II**: for symmetric Ω and `m ∈ ℤ^ι`,
`θ(z + Ωm) = exp(-πi mᵀΩm - 2πi mᵀz) θ(z)`. -/
theorem riemannTheta_add_period {Ω : Matrix ι ι ℂ} (hΩ : Ω.IsSymm) (z : ι → ℂ)
    (m : ι → ℤ) :
    riemannTheta Ω (z + Ω *ᵥ intVec m) =
      cexp (-π * I * thetaQuad Ω (intVec m) - 2 * π * I * thetaPair (intVec m) z) *
        riemannTheta Ω z := by
  simp only [riemannTheta, thetaTerm_add_period hΩ]
  rw [tsum_mul_left]
  congr 1
  exact (Equiv.addRight m).tsum_eq (thetaTerm Ω z)

/-- Combined quasi-periodicity under the full period lattice `ℤ^ι + Ωℤ^ι`. -/
theorem riemannTheta_add_lattice {Ω : Matrix ι ι ℂ} (hΩ : Ω.IsSymm) (z : ι → ℂ)
    (a b : ι → ℤ) :
    riemannTheta Ω (z + intVec a + Ω *ᵥ intVec b) =
      cexp (-π * I * thetaQuad Ω (intVec b) - 2 * π * I * thetaPair (intVec b) z) *
        riemannTheta Ω z := by
  rw [riemannTheta_add_period hΩ, riemannTheta_add_int, thetaPair_add_right,
    thetaPair_intVec]
  congr 1
  have : -π * I * thetaQuad Ω (intVec b) -
      2 * π * I * (thetaPair (intVec b) z + ((∑ i, b i * a i : ℤ) : ℂ)) =
      (-π * I * thetaQuad Ω (intVec b) - 2 * π * I * thetaPair (intVec b) z) +
        ((-∑ i, b i * a i : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
  rw [this, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-! ### Evenness -/

theorem thetaTerm_neg (Ω : Matrix ι ι ℂ) (z : ι → ℂ) (n : ι → ℤ) :
    thetaTerm Ω (-z) n = thetaTerm Ω z (-n) := by
  rw [thetaTerm_eq, thetaTerm_eq, intVec_neg, thetaQuad_neg, thetaPair_neg_right,
    thetaPair_neg_left]

/-- **Parity**: θ is even, θ(-z) = θ(z). -/
theorem riemannTheta_neg (Ω : Matrix ι ι ℂ) (z : ι → ℂ) :
    riemannTheta Ω (-z) = riemannTheta Ω z := by
  simp only [riemannTheta, thetaTerm_neg]
  exact (Equiv.neg (ι → ℤ)).tsum_eq (thetaTerm Ω z)

end ArithCoh.Theta
