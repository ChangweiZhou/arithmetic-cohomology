module

public import RequestProject.Archimedean.WentworthInfiniteFourierDiskBridge

set_option autoImplicit false

/-!
# A genuine unbounded forward Fourier propagation with bounded total inverse

For fixed inward log-radius t>0, the exterior-disk Fourier continuation
E_t is unbounded as an operator with the unweighted ℓ² graph domain:
unit single-frequency vectors have image squared-energy exp(2*n*t),
which is unbounded in n.

This is formally separate from the previous verified theorem that the
inverse is defined on ALL square-summable output sequences and
contractive. Both claims are made about the same literal functions
and the same correctly restricted graph domain.

The lemma does NOT assert analogous domains/ranges for Wentworth's
frequency-mixing geometric Riemann-surface operator.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthFourierDomain

/-- A real Fourier unit basis vector (including k=0 constant mode). -/
def singleMode (k : ℕ) : ℕ → ℝ :=
  fun n => if n = k then 1 else 0

/-- The single-frequency vector has finite-support squared energy. -/
theorem singleMode_squareSummable (k : ℕ) :
    SquareSummable (singleMode k) := by
  change Summable (fun n : ℕ => (singleMode k n)^2)
  apply summable_of_hasFiniteSupport
  refine (Set.finite_singleton k).subset ?_
  intro n hn
  change (singleMode k n)^2 ≠ 0 at hn
  by_contra hnk
  have hne : n ≠ k := by simpa using hnk
  simp [singleMode, hne] at hn

/-- The image of every individual frequency belongs to the weighted
graph domain, regardless of how large the frequency is. -/
theorem singleMode_mem_domain (t : ℝ) (k : ℕ) :
    InwardDomain t (singleMode k) := by
  change Summable (fun n : ℕ => (inward t (singleMode k) n)^2)
  apply summable_of_hasFiniteSupport
  refine (Set.finite_singleton k).subset ?_
  intro n hn
  change (inward t (singleMode k) n)^2 ≠ 0 at hn
  by_contra hnk
  have hne : n ≠ k := by simpa using hnk
  simp [inward, singleMode, hne] at hn

theorem singleMode_energy (k : ℕ) :
    (∑' n : ℕ, (singleMode k n)^2) = 1 := by
  have h :
      (fun n : ℕ => (singleMode k n)^2) =
        fun n : ℕ => if n = k then (1 : ℝ) else 0 := by
    funext n
    by_cases hnk : n = k <;> simp [singleMode, hnk]
  rw [h]
  simp

theorem inward_singleMode_energy (t : ℝ) (k : ℕ) :
    (∑' n : ℕ, (inward t (singleMode k) n)^2) =
      (inwardWeight t k)^2 := by
  have h :
      (fun n : ℕ => (inward t (singleMode k) n)^2) =
        fun n : ℕ => if n = k then (inwardWeight t k)^2 else 0 := by
    funext n
    by_cases hnk : n = k
    · subst n
      simp [inward, singleMode]
    · simp [inward, singleMode, hnk]
  rw [h]
  simp

/-- The exponential multiplier grows beyond every finite constant
for every strictly positive inward logarithmic radius. -/
theorem inwardWeight_unbounded (t : ℝ) (ht : 0 < t) (B : ℝ) :
    ∃ n : ℕ, B < inwardWeight t n := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((B - 1) / t)
  refine ⟨n, ?_⟩
  have hprod : B - 1 < (n : ℝ) * t := (div_lt_iff₀ ht).mp hn
  unfold inwardWeight
  calc
    B < (n : ℝ) * t + 1 := by linarith
    _ ≤ Real.exp ((n : ℝ) * t) := Real.add_one_le_exp _

/-- Inward propagation has no global squared-energy operator bound,
even on the finitely supported core of its honest ℓ² graph domain.
This is the rigorous counterpart of the source's 'unbounded E'
terminology. Its inverse is nevertheless total and contractive by
outward_squareSummable / outward_energy_le in the preceding module. -/
theorem no_global_forward_energy_bound (t : ℝ) (ht : 0 < t) :
    ¬ ∃ C : ℝ, ∀ f : ℕ → ℝ,
      SquareSummable f → InwardDomain t f →
      (∑' n : ℕ, (inward t f n)^2) ≤
        C * (∑' n : ℕ, (f n)^2) := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := inwardWeight_unbounded t ht (max C 1)
  have hbound := hC (singleMode k)
    (singleMode_squareSummable k) (singleMode_mem_domain t k)
  rw [inward_singleMode_energy, singleMode_energy, mul_one] at hbound
  have h1 : 1 < inwardWeight t k :=
    lt_of_le_of_lt (le_max_right _ _) hk
  have hC' : C < inwardWeight t k :=
    lt_of_le_of_lt (le_max_left _ _) hk
  have hpos : 0 ≤ inwardWeight t k :=
    (Real.exp_pos _).le
  have hstrict : 0 < (inwardWeight t k - 1) * inwardWeight t k :=
    mul_pos (sub_pos.mpr h1) (lt_trans zero_lt_one h1)
  nlinarith

end ArithCoh.Archimedean.WentworthFourierDomain

end
