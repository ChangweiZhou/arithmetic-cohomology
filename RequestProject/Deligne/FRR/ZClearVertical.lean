import Mathlib.Data.Finsupp.Order
import Mathlib.Algebra.Group.Submonoid.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Clearing vertical poles (worker wF1, row Z15 (iii) on the generic fibre)

Abstract form of "multiply by a nonzero constant `a ∈ O_K` to remove the vertical poles":
`δ : G → (P →₀ ℤ)` multiplicative (the divisor of a rational function), `T ⊆ G` a submonoid of
effective elements (the nonzero constants), every non-horizontal prime a zero of some `t ∈ T`.
* `frrZ_divisor_pow`: `δ (t^k) = k • δ t`;
* `frrZ_clear_finset`: prescribed orders at finitely many vertical primes by one `t ∈ T`;
* **`frrZ_clear_vertical`**: `d ≥ 0` at horizontal primes ⇒ `d + δ t ≥ 0` for some `t ∈ T`.
-/
noncomputable section
set_option autoImplicit false
namespace ArithCoh.Deligne.FRR
section Clear
variable {G P : Type} [CommMonoid G] (δ : G → P →₀ ℤ) (hmul : ∀ g h, δ (g * h) = δ g + δ h)
  (hone : δ 1 = 0) (T : Submonoid G) (hT : ∀ t ∈ T, 0 ≤ δ t)

include hmul hone in
theorem frrZ_divisor_pow (t : G) (k : ℕ) : δ (t ^ k) = k • δ t := by
  induction k with
  | zero => rw [pow_zero, hone, zero_smul]
  | succ k ih => rw [pow_succ, hmul, ih, succ_nsmul]

include hmul hone hT in
/-- Finitely many prescribed lower bounds at "vertical" primes are met by one element of `T`. -/
theorem frrZ_clear_finset (S : Finset P) (hS : ∀ q ∈ S, ∃ t ∈ T, 1 ≤ δ t q) (n : P → ℕ) :
    ∃ t ∈ T, ∀ q ∈ S, (n q : ℤ) ≤ δ t q := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, T.one_mem, fun q hq => absurd hq (Finset.notMem_empty q)⟩
  | insert q S hqS ih =>
    obtain ⟨t', ht', h'⟩ := ih (fun q' hq' => hS q' (Finset.mem_insert_of_mem hq'))
    obtain ⟨tq, htq, hq1⟩ := hS q (Finset.mem_insert_self q S)
    refine ⟨t' * tq ^ n q, T.mul_mem ht' (T.pow_mem htq _), fun q'' hq'' => ?_⟩
    rw [hmul, frrZ_divisor_pow δ hmul hone, Finsupp.add_apply, Finsupp.smul_apply, nsmul_eq_mul]
    have h0 : ∀ r, 0 ≤ δ t' r := fun r => hT t' ht' r
    have h1 : ∀ r, 0 ≤ δ tq r := fun r => hT tq htq r
    rcases Finset.mem_insert.mp hq'' with rfl | hq''
    · nlinarith [h0 q'']
    · nlinarith [h' q'' hq'', h1 q'', (n q).cast_nonneg (α := ℤ)]

include hmul hone hT in
/-- **Clearing vertical poles**: if `d ≥ 0` at every horizontal prime (`H`) and every non-horizontal
prime is a zero of some element of `T`, then `d + δ t ≥ 0` for some `t ∈ T`. -/
theorem frrZ_clear_vertical (H : P → Prop) (hV : ∀ q, ¬ H q → ∃ t ∈ T, 1 ≤ δ t q)
    (d : P →₀ ℤ) (hd : ∀ q, H q → 0 ≤ d q) : ∃ t ∈ T, 0 ≤ d + δ t := by
  classical
  obtain ⟨t, ht, hle⟩ := frrZ_clear_finset δ hmul hone T hT (d.support.filter fun q => d q < 0)
    (fun q hq => hV q fun hH => absurd (hd q hH) (not_le.mpr (Finset.mem_filter.mp hq).2))
    (fun q => (-d q).toNat)
  refine ⟨t, ht, fun q => ?_⟩
  simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_add, Pi.add_apply]
  by_cases hq : d q < 0
  · have := hle q (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hq.ne, hq⟩)
    rw [Int.toNat_of_nonneg (by linarith)] at this
    linarith
  · have h0 : 0 ≤ δ t q := hT t ht q
    linarith
end Clear
end ArithCoh.Deligne.FRR
