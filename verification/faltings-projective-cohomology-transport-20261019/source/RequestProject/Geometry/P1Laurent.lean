module

public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.Tactic.Positivity

/-!
# Laurent-coefficient infrastructure for the standard two-chart model of `ℙ¹`

Throughout, `R` is a commutative ring and `M` an `R`-module (coefficients; `M = R` is the
structure sheaf, `M = Dinv` is the twist by the inverse different).

We model

* `M[x]      := ℕ →₀ M`     (finite sums `Σ a_k x^k`, `k ≥ 0`),
* `M[x,x⁻¹]  := ℤ →₀ M`     (finite Laurent sums `Σ a_k x^k`, `k ∈ ℤ`).

For `M = R` these are the underlying `R`-modules of `Polynomial R` (via `Polynomial.toFinsupp`)
and of `LaurentPolynomial R = AddMonoidAlgebra R ℤ`; the comparison with the actual rings `R[X]`
and `R[T;T⁻¹]` is proved in `RequestProject/Geometry/P1Cech.lean`.

The two *restriction maps* to the overlap, in the fixed convention `e∞ = x^n e₀`, `y = x⁻¹`:

* `res0 : M[x] → M[x,x⁻¹]`, `x^k e₀ ↦ x^k e₀`;
* `resInf n : M[y] → M[x,x⁻¹]`, `y^j e∞ ↦ x^{n-j} e₀`.

Main facts (coefficient extraction, finite support, uniqueness of coefficients):
`res0_apply`, `resInf_apply`, `res0_single`, `resInf_single`, `laurent_eq_sum_single`.
-/

@[expose] public section

noncomputable section

namespace ArithCoh.P1

variable (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]

/-- Restriction from the chart `U₀ = Spec R[x]` to the overlap `U₀∞ = Spec R[x,x⁻¹]`, in the frame
`e₀`: `Σ a_k x^k ↦ Σ a_k x^k`. -/
def res0 : (ℕ →₀ M) →ₗ[R] (ℤ →₀ M) := Finsupp.lmapDomain M R (fun k : ℕ => (k : ℤ))

/-- Restriction from the chart `U∞ = Spec R[y]` to the overlap, rewritten in the frame `e₀` using
`y = x⁻¹` and `e∞ = x^n e₀`: `Σ b_j y^j e∞ ↦ Σ b_j x^{n-j} e₀`. -/
def resInf (n : ℤ) : (ℕ →₀ M) →ₗ[R] (ℤ →₀ M) :=
  Finsupp.lmapDomain M R (fun j : ℕ => n - (j : ℤ))

variable {R M}

lemma res0_single (k : ℕ) (m : M) :
    res0 R M (Finsupp.single k m) = Finsupp.single (k : ℤ) m := by
  simp [res0]

lemma resInf_single (n : ℤ) (j : ℕ) (m : M) :
    resInf R M n (Finsupp.single j m) = Finsupp.single (n - (j : ℤ)) m := by
  simp [resInf]

/-- Coefficient extraction for `res0`. -/
lemma res0_apply (f : ℕ →₀ M) (k : ℤ) :
    res0 R M f k = if 0 ≤ k then f k.toNat else 0 := by
  unfold res0
  rw [Finsupp.lmapDomain_apply]
  split_ifs with hk
  · obtain ⟨j, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    rw [Finsupp.mapDomain_apply (f := fun k : ℕ => (k : ℤ)) Nat.cast_injective]
    simp
  · apply Finsupp.mapDomain_notin_range
    rintro ⟨j, rfl⟩
    exact hk (by positivity)

/-- Coefficient extraction for `resInf`. -/
lemma resInf_apply (n : ℤ) (g : ℕ →₀ M) (k : ℤ) :
    resInf R M n g k = if k ≤ n then g (n - k).toNat else 0 := by
  unfold resInf
  rw [Finsupp.lmapDomain_apply]
  have hinj : Function.Injective (fun j : ℕ => n - (j : ℤ)) := by
    intro a b h; simpa using h
  split_ifs with hk
  · have hk' : k = n - (((n - k).toNat : ℕ) : ℤ) := by omega
    rw [hk', Finsupp.mapDomain_apply hinj]
    congr 1
    omega
  · apply Finsupp.mapDomain_notin_range
    rintro ⟨j, rfl⟩
    exact hk (by simp)

/-- **Uniqueness of Laurent coefficients / finite-support decomposition.**  Every finite Laurent
sum is the (finite) sum of its monomials `a_k x^k` over its support. -/
lemma laurent_eq_sum_single (η : ℤ →₀ M) :
    η = η.sum (fun k m => Finsupp.single k m) :=
  (Finsupp.sum_single η).symm

/-- Two finite Laurent sums are equal iff all their coefficients agree. -/
lemma laurent_ext_iff (η η' : ℤ →₀ M) : η = η' ↔ ∀ k, η k = η' k :=
  ⟨fun h _ => h ▸ rfl, fun h => Finsupp.ext h⟩

/-- The three coefficient ranges used throughout: nonnegative powers, powers `≤ n`, and the
middle interval `(n, 0)`, cover `ℤ`. -/
lemma int_trichotomy (n k : ℤ) : 0 ≤ k ∨ k ≤ n ∨ (n < k ∧ k < 0) := by omega

end ArithCoh.P1
