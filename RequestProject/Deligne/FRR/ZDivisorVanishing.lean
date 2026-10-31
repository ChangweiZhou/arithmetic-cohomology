import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finsupp.Order

/-! # Row Z15 (ii): the algebra behind `h⁰(D) = 0` for `deg D < 0` (worker wF1)

The algebraic steps of `h⁰(D) = 0` when `deg D < 0` on FRR's surface (adapter
docs/consumer_patches/FaltingsZetaH0NegativeDegree.lean):
* `frrZ_dvr_exponent_nonneg`, `frrZ_dvr_mem_of_exponent_nonneg`: in a DVR `R` with fraction field `F`, if
  `f = u·ϖ^k` (`u` a unit, `ϖ` irreducible), then `f ∈ R ↔ 0 ≤ k`. Applied to FRR's
  `frrCanonicalOrdFun_spec`, this is `ord_q f ≥ 0 ↔ f ∈ O_{X,q}`.
* `frrZ_nontrivial_of_finrank_ne_zero`: `dim_K (K ⊗_R M) ≠ 0` forces `M ≠ 0`.
* `frrZ_finsuppDegree_nonneg`: if `deg ≥ 0` on primes, `deg E = 0` and `D + E ≥ 0`, then `deg D ≥ 0`
  (FRR's `finiteGenericDegree deg D = D.sum (fun p a => a * deg p)`, with `E = div f`).
* `frrZ_prod_zpow_support`, `frrZ_prod_zpow_add`: local equations `∏_{p ∈ supp D} τ_p^{D p}` may be taken over
  any finite `S ⊇ supp D`; then `φ_{D+E} = φ_D φ_E`.
-/
noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace ArithCoh.Deligne.FRR

section DVR
variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {F : Type*} [Field F] [Algebra R F] [IsFractionRing R F]

/-- **`f = u ϖ^k ∈ R` forces `k ≥ 0`.** -/
theorem frrZ_dvr_exponent_nonneg {ϖ : R} (hϖ : Irreducible ϖ) (u : Rˣ) (k : ℤ) (r : R)
    (h : algebraMap R F r = algebraMap R F (u : R) * (algebraMap R F ϖ) ^ k) : 0 ≤ k := by
  by_contra hk
  push_neg at hk
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) := ⟨k.natAbs, by omega⟩
  have hπ : algebraMap R F ϖ ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hϖ.ne_zero)
  have hm0 : 0 < m := by omega
  have h2 : algebraMap R F (r * ϖ ^ m) = algebraMap R F (u : R) := by
    rw [map_mul, map_pow, h, hm, zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hπ),
      mul_one]
  have h3 : r * ϖ ^ m = u := IsFractionRing.injective R F h2
  have hdvd : ϖ ∣ (u : R) := ⟨r * ϖ ^ (m - 1), by
    rw [← h3]
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    ring⟩
  exact hϖ.not_isUnit (isUnit_of_dvd_unit hdvd u.isUnit)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R F] in
/-- **`k ≥ 0` puts `u ϖ^k` in `R`.** -/
theorem frrZ_dvr_mem_of_exponent_nonneg (ϖ : R) (u : Rˣ) (k : ℤ) (hk : 0 ≤ k) :
    algebraMap R F (u : R) * (algebraMap R F ϖ) ^ k = algebraMap R F ((u : R) * ϖ ^ k.toNat) := by
  rw [map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg hk]

end DVR

/-- A base change of positive dimension comes from a nonzero module. -/
theorem frrZ_nontrivial_of_finrank_ne_zero {R : Type*} [CommRing R] (K : Type*) [Field K] [Algebra R K]
    (M : Type*) [AddCommGroup M] [Module R M] (h : Module.finrank K (K ⊗[R] M) ≠ 0) : Nontrivial M := by
  by_contra hM
  rw [not_nontrivial_iff_subsingleton] at hM
  haveI : Subsingleton (K ⊗[R] M) := by
    refine ⟨fun a b => ?_⟩
    have hz : ∀ t : K ⊗[R] M, t = 0 := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul x m => rw [Subsingleton.elim m 0, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    rw [hz a, hz b]
  exact h (Module.finrank_zero_of_subsingleton (R := K))

/-- **Degree of an effective `D + E` with `deg E = 0`**: `deg D ≥ 0`. -/
theorem frrZ_finsuppDegree_nonneg {Pr : Type*} (deg : Pr → ℝ) (hdeg : ∀ p, 0 ≤ deg p) (D E : Pr →₀ ℤ)
    (hE : E.sum (fun p a => (a : ℝ) * deg p) = 0) (h : 0 ≤ D + E) :
    0 ≤ D.sum (fun p a => (a : ℝ) * deg p) := by
  have hadd : (D + E).sum (fun p a => (a : ℝ) * deg p) =
      D.sum (fun p a => (a : ℝ) * deg p) + E.sum (fun p a => (a : ℝ) * deg p) :=
    Finsupp.sum_add_index' (fun p => by simp) (fun p a b => by push_cast; ring)
  have hnn : 0 ≤ (D + E).sum (fun p a => (a : ℝ) * deg p) :=
    Finset.sum_nonneg fun p _ => mul_nonneg (by exact_mod_cast h p) (hdeg p)
  linarith

section Products
variable {Pr G : Type*} [CommGroup G] (τ : Pr → G)

theorem frrZ_prod_zpow_support (D : Pr →₀ ℤ) (S : Finset Pr) (hS : D.support ⊆ S) :
    ∏ p ∈ D.support, τ p ^ D p = ∏ p ∈ S, τ p ^ D p :=
  Finset.prod_subset hS fun p _ hp => by rw [Finsupp.notMem_support_iff.mp hp, zpow_zero]

/-- **`φ_{D+E} = φ_D φ_E`** for local equations taken over a common `S`. -/
theorem frrZ_prod_zpow_add [DecidableEq Pr] (D E : Pr →₀ ℤ) (S : Finset Pr) (hD : D.support ⊆ S)
    (hE : E.support ⊆ S) :
    ∏ p ∈ (D + E).support, τ p ^ (D + E) p =
      (∏ p ∈ D.support, τ p ^ D p) * ∏ p ∈ E.support, τ p ^ E p := by
  rw [frrZ_prod_zpow_support τ D S hD, frrZ_prod_zpow_support τ E S hE,
    frrZ_prod_zpow_support τ (D + E) S (Finsupp.support_add.trans (Finset.union_subset hD hE)),
    ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ => by rw [Finsupp.add_apply, zpow_add]

end Products

end ArithCoh.Deligne.FRR
