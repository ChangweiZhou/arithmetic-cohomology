import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finsupp.SMulWithZero
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! # `(F_v, D) = log N(v)·deg D`: reduction to primes, and failure for rescaled fibres (worker wF2)

FRR row `FaltingsHodgeFibreDegree N X F` (rr/FaltingsHodgeIndexInput.lean). FRR's divisors are
`(Pr →₀ ℤ) × (W → ℝ)` (`FormalArakelovDivisor`), `deg D = D.1.sum (fun q n => n · deg q)`
(`finiteGenericDegree`), `finitePrime q = (single q 1, 0)`, `includeInfinite r = (0, r)`.
* **`frrHFD_of_primes`**: an additive `φ` (FRR: `D ↦ (F_v, D)`) with `φ(q) = L·deg q` on primes and
  `φ(0, r) = 0` satisfies `φ D = L·deg D` for every `D`.
* **`frrHFD_not_both`**: if `φ₂ = 2φ` (FRR: the fibre input with doubled multiplicities, still a
  valid `FaltingsHodgeFullFibreInput`) and both satisfy `ψ D = L·deg D` with `L ≠ 0`, then
  `deg ≡ 0`. So the row cannot hold for every fibre input; it is a statement about the actual
  multiplicities (`actualRRFibreHodgeInput`).
* `frrHFD_nonempty_place`: `𝓞_K` has a finite place (so the failure is not vacuous).
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Deligne.FRR

variable {Pr W : Type*}

/-- The generic degree `Σ_q n_q deg q` (FRR's `finiteGenericDegree`, verbatim body). -/
def frrHFDDeg (deg : Pr → ℝ) (d : Pr →₀ ℤ) : ℝ := d.sum (fun q n => (n : ℝ) * deg q)

theorem frrHFD_finite_of_primes (φ : (Pr →₀ ℤ) × (W → ℝ) →+ ℝ) (deg : Pr → ℝ) (L : ℝ)
    (hprime : ∀ q, φ (Finsupp.single q 1, 0) = L * deg q) (d : Pr →₀ ℤ) :
    φ (d, 0) = L * frrHFDDeg deg d := by
  induction d using Finsupp.induction_linear with
  | zero => simp [frrHFDDeg, show ((0 : Pr →₀ ℤ), (0 : W → ℝ)) = 0 from rfl]
  | add d e hd he =>
      have hsplit : ((d + e, 0) : (Pr →₀ ℤ) × (W → ℝ)) = (d, 0) + (e, 0) := by simp
      rw [hsplit, map_add, hd, he, frrHFDDeg, frrHFDDeg, frrHFDDeg,
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ a b => by push_cast; ring)]
      ring
  | single q n =>
      have hs : ((Finsupp.single q n, 0) : (Pr →₀ ℤ) × (W → ℝ)) =
          n • ((Finsupp.single q 1, 0) : (Pr →₀ ℤ) × (W → ℝ)) := by
        refine Prod.ext ?_ (by simp)
        rw [Prod.smul_fst, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [hs, map_zsmul, hprime, frrHFDDeg, Finsupp.sum_single_index (by simp), zsmul_eq_mul]
      ring

/-- **Reduction to primes.** -/
theorem frrHFD_of_primes (φ : (Pr →₀ ℤ) × (W → ℝ) →+ ℝ) (deg : Pr → ℝ) (L : ℝ)
    (hprime : ∀ q, φ (Finsupp.single q 1, 0) = L * deg q) (hinf : ∀ r, φ (0, r) = 0)
    (D : (Pr →₀ ℤ) × (W → ℝ)) : φ D = L * frrHFDDeg deg D.1 := by
  have hD : D = (D.1, 0) + (0, D.2) := by ext <;> simp
  rw [hD, map_add, hinf, add_zero, frrHFD_finite_of_primes φ deg L hprime]
  simp

/-- Primes on which `φ` is determined by a weighted row: `φ(q) = Σ_c a_c κ(c, q)`. Vertical primes
`q` with `Σ_c a_c κ(q, c) = 0` (FRR: `(q, F_v) = 0`, `faltingsHodge_fibreMatrix_row_zero`) and
`deg q = 0` satisfy the prime identity, by symmetry of `κ`. -/
theorem frrHFD_prime_of_row_zero {ι : Type*} (s : Finset ι) (a : ι → ℝ) (κ : ι → ι → ℝ)
    (hsym : ∀ c q, κ c q = κ q c) (q : ι) (hrow : ∑ c ∈ s, κ q c * a c = 0) (L degq : ℝ)
    (hdeg : degq = 0) : ∑ c ∈ s, a c * κ c q = L * degq := by
  rw [hdeg, mul_zero, ← hrow]
  exact Finset.sum_congr rfl fun c _ => by rw [hsym]; ring

/-- **The row is not invariant under rescaling the fibre.** -/
theorem frrHFD_not_both {Dv : Type*} (φ φ₂ : Dv → ℝ) (deg : Dv → ℝ) (L : ℝ) (hL : L ≠ 0)
    (h₂ : ∀ D, φ₂ D = 2 * φ D) (h : ∀ D, φ D = L * deg D) (h' : ∀ D, φ₂ D = L * deg D)
    (D : Dv) : deg D = 0 := by
  have := h' D
  rw [h₂, h] at this
  have : L * deg D = 0 := by linarith
  exact (mul_eq_zero.mp this).resolve_left hL

/-- `𝓞_K` has a nonzero prime: the set of finite places is nonempty. -/
theorem frrHFD_nonempty_place (K : Type*) [Field K] [NumberField K] :
    Nonempty (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K)) := by
  obtain ⟨p, hne, hp⟩ :=
    (Ring.not_isField_iff_exists_prime (R := NumberField.RingOfIntegers K)).mp
      (NumberField.RingOfIntegers.not_isField K)
  exact ⟨⟨p, hp, hne⟩⟩

end ArithCoh.Deligne.FRR
