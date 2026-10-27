module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Tactic.Ring

/-!
# Gate A, kernel K5: finite correction products and specialized limits

Isolated namespace `GateAKernels.Task5`.

* `thetaFactor x y a M k = (1 - a^(k*M) * x^M) * (1 - a^(k*M) * y^M)`
* `partialCorrection x y a M n = ∏ k ∈ range n, thetaFactor x y a M (k+1)`

The definitions are stated over an arbitrary commutative ring (in particular over any
field `K`), so that the same definition can be used on a source ring `A` and pushed
forward along a ring hom `f : A →+* K`.
-/

@[expose] public section

namespace GateAKernels.Task5

open Finset Filter Topology

section Defs

variable {R : Type*} [CommRing R]

/-- `thetaFactor x y a M k = (1 - a^(k*M) x^M) (1 - a^(k*M) y^M)`. -/
def thetaFactor (x y a : R) (M k : ℕ) : R :=
  (1 - a ^ (k * M) * x ^ M) * (1 - a ^ (k * M) * y ^ M)

/-- `partialCorrection x y a M n = ∏_{k < n} thetaFactor x y a M (k+1)`. -/
def partialCorrection (x y a : R) (M n : ℕ) : R :=
  ∏ k ∈ range n, thetaFactor x y a M (k + 1)

/-- The explicit finite product appearing on the right-hand side of milestone one. -/
def explicitProduct {K : Type*} [Field K] (x a : K) (M n : ℕ) : K :=
  ∏ k ∈ range n, ((1 - (a ^ M) ^ (k + 1) * x ^ M) * (1 - (a ^ M) ^ (k + 2) / x ^ M))

/-- Ring homs commute with `thetaFactor`. -/
theorem map_thetaFactor {S : Type*} [CommRing S] (f : R →+* S) (x y a : R) (M k : ℕ) :
    f (thetaFactor x y a M k) = thetaFactor (f x) (f y) (f a) M k := by
  simp only [thetaFactor, map_mul, map_sub, map_one, map_pow]

/-- Ring homs commute with `partialCorrection` (via `map_prod`). -/
theorem map_partialCorrection {S : Type*} [CommRing S] (f : R →+* S) (x y a : R) (M n : ℕ) :
    f (partialCorrection x y a M n) = partialCorrection (f x) (f y) (f a) M n := by
  simp only [partialCorrection, map_prod, map_thetaFactor]

end Defs

section MilestoneOne

variable {K : Type*} [Field K]

/-- Termwise identity, valid for all `x` (including `x = 0`) and all `M` (including `M = 0`). -/
theorem thetaFactor_succ_div (x a : K) (M k : ℕ) :
    thetaFactor x (a / x) a M (k + 1)
      = (1 - (a ^ M) ^ (k + 1) * x ^ M) * (1 - (a ^ M) ^ (k + 2) / x ^ M) := by
  unfold thetaFactor
  rw [← pow_mul, ← pow_mul, mul_comm M (k + 1), div_pow, mul_div_assoc', ← pow_add,
    show (k + 1) * M + M = M * (k + 2) by ring]

/-- **Milestone one.** No hypothesis `x ≠ 0` and no hypothesis `M ≠ 0`. -/
theorem partialCorrection_div (x a : K) (M n : ℕ) :
    partialCorrection x (a / x) a M n
      = ∏ k ∈ range n, ((1 - (a ^ M) ^ (k + 1) * x ^ M) * (1 - (a ^ M) ^ (k + 2) / x ^ M)) := by
  unfold partialCorrection
  exact prod_congr rfl fun k _ => thetaFactor_succ_div x a M k

theorem partialCorrection_div_eq_explicitProduct (x a : K) (M n : ℕ) :
    partialCorrection x (a / x) a M n = explicitProduct x a M n :=
  partialCorrection_div x a M n

/-- Sanity check at `x = 0` (Lean: `a / 0 = 0`, `0⁻¹ = 0`), for `M ≠ 0`:
both sides equal `1`. -/
theorem partialCorrection_div_zero (a : K) (M n : ℕ) (hM : M ≠ 0) :
    partialCorrection (0 : K) (a / 0) a M n = 1 ∧
      (∏ k ∈ range n, ((1 - (a ^ M) ^ (k + 1) * (0 : K) ^ M)
        * (1 - (a ^ M) ^ (k + 2) / (0 : K) ^ M))) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [partialCorrection_div]; simp [zero_pow hM]
  · simp [zero_pow hM]

/-- Sanity check at `M = 0`: both sides equal `0 ^ n` (every factor is `(1-1)(1-1) = 0`). -/
theorem partialCorrection_div_M_zero (x a : K) (n : ℕ) :
    partialCorrection x (a / x) a 0 n = 0 ^ n ∧
      (∏ k ∈ range n, ((1 - (a ^ 0) ^ (k + 1) * x ^ 0) * (1 - (a ^ 0) ^ (k + 2) / x ^ 0))) =
        0 ^ n := by
  refine ⟨?_, ?_⟩
  · rw [partialCorrection_div]; simp
  · simp

/-- **Specialization.** For a ring hom `f : A →+* K` from a commutative ring, with
`f y = f a / f x`, the pushed-forward source product is the explicit product. Derived from
`map_prod`/`map_pow` (`map_partialCorrection`) and milestone one. -/
theorem map_partialCorrection_eq {A : Type*} [CommRing A] (f : A →+* K) (x y a : A)
    (hy : f y = f a / f x) (M n : ℕ) :
    f (partialCorrection x y a M n)
      = ∏ k ∈ range n, ((1 - (f a ^ M) ^ (k + 1) * f x ^ M)
          * (1 - (f a ^ M) ^ (k + 2) / f x ^ M)) := by
  rw [map_partialCorrection, hy, partialCorrection_div]

/-- Half-period sign: for `δ ^ 2 = 1`, the sign disappears at even level `M = 2N`. -/
theorem partialCorrection_sign {R : Type*} [CommRing R] (δ x y a : R) (hδ : δ ^ 2 = 1)
    (N n : ℕ) :
    partialCorrection (δ * x) (δ * y) a (2 * N) n = partialCorrection x y a (2 * N) n := by
  have h : ∀ z : R, (δ * z) ^ (2 * N) = z ^ (2 * N) := fun z => by
    rw [mul_pow, pow_mul, hδ, one_pow, one_mul]
  simp only [partialCorrection, thetaFactor, h]

/-- Integration consumer instance: `x = v / ρ^j`, `y = ρ / x`, `a = ρ`, `M = 2N`. -/
theorem partialCorrection_chart (v ρ : K) (j N n : ℕ) :
    partialCorrection (v / ρ ^ j) (ρ / (v / ρ ^ j)) ρ (2 * N) n
      = ∏ k ∈ range n, ((1 - (ρ ^ (2 * N)) ^ (k + 1) * (v / ρ ^ j) ^ (2 * N))
          * (1 - (ρ ^ (2 * N)) ^ (k + 2) / (v / ρ ^ j) ^ (2 * N))) :=
  partialCorrection_div _ _ _ _

/-- Integration consumer with half-period sign `δ ^ 2 = 1`: `x = δ v / ρ^j`, `y = ρ / x`. -/
theorem partialCorrection_chart_sign (δ v ρ : K) (hδ : δ ^ 2 = 1) (j N n : ℕ) :
    partialCorrection (δ * (v / ρ ^ j)) (ρ / (δ * (v / ρ ^ j))) ρ (2 * N) n
      = ∏ k ∈ range n, ((1 - (ρ ^ (2 * N)) ^ (k + 1) * (v / ρ ^ j) ^ (2 * N))
          * (1 - (ρ ^ (2 * N)) ^ (k + 2) / (v / ρ ^ j) ^ (2 * N))) := by
  rw [partialCorrection_div]
  have h : (δ * (v / ρ ^ j)) ^ (2 * N) = (v / ρ ^ j) ^ (2 * N) := by
    rw [mul_pow, pow_mul, hδ, one_pow, one_mul]
  simp only [h]

end MilestoneOne

section MilestoneTwo

variable {K : Type*} [Field K] [TopologicalSpace K] [T2Space K]

/-- **Milestone two (uniqueness of the specialized limit).** If the pushed-forward source
partial products tend to `f L`, and the explicit finite products tend to `C`, then
`f L = C`. Only Hausdorffness of `K` is used. -/
theorem specialized_limit_unique {A : Type*} [CommRing A] (f : A →+* K) (x y a L : A)
    (hy : f y = f a / f x) (M : ℕ) (C : K)
    (hL : Tendsto (fun n => f (partialCorrection x y a M n)) atTop (𝓝 (f L)))
    (hC : Tendsto (fun n => ∏ k ∈ range n, ((1 - (f a ^ M) ^ (k + 1) * f x ^ M)
          * (1 - (f a ^ M) ^ (k + 2) / f x ^ M))) atTop (𝓝 C)) :
    f L = C := by
  refine tendsto_nhds_unique ?_ hC
  simpa only [map_partialCorrection_eq f x y a hy M] using hL

/-- **Milestone two, continuity version.** Convergence of the source partial products in
`A` plus continuity of `f` gives the first convergence. -/
theorem specialized_limit_unique_of_continuous {A : Type*} [CommRing A] [TopologicalSpace A]
    (f : A →+* K) (hf : Continuous f) (x y a L : A)
    (hy : f y = f a / f x) (M : ℕ) (C : K)
    (hA : Tendsto (fun n => partialCorrection x y a M n) atTop (𝓝 L))
    (hC : Tendsto (fun n => ∏ k ∈ range n, ((1 - (f a ^ M) ^ (k + 1) * f x ^ M)
          * (1 - (f a ^ M) ^ (k + 2) / f x ^ M))) atTop (𝓝 C)) :
    f L = C :=
  specialized_limit_unique f x y a L hy M C ((hf.tendsto L).comp hA) hC

end MilestoneTwo

end GateAKernels.Task5

end
