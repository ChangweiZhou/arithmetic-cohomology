module

/- Private bounded import/prefix compatibility cut of exact revision 868295142f2171d99ca747acc42b32e15d655e9b. Existing declaration bodies are unchanged. SOURCE ONLY until a source-bound receipt records acceptance. -/

public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
Source-only critical-path local algebra for the ORIGINAL component ideal.
No external port; no regularity, dimension bound, prime-stalk attachment or
Cartier conclusion for the arithmetic surface is asserted by this file.

The ring may have zero divisors. In particular the first theorem includes
zero maximal ideal and Artinian/nonreduced quotients. Its finite-generation
input is the actual IsNoetherianRing instance, used by Krull and Nakayama.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open IsLocalRing
namespace ArithCoh.Faltings.Calculus
variable {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A]

/-- Principal maximal ideal implies every ideal is principal, even with
nilpotents. Krull intersection replaces domain factorization. -/
theorem local_principalIdealRing_of_maximalIdeal_principal
    (hm : (maximalIdeal A).IsPrincipal) : IsPrincipalIdealRing A := by
  classical
  obtain ⟨y, hy⟩ := hm
  change maximalIdeal A = Ideal.span {y} at hy
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · subst I
    infer_instance
  have he : ∃ n : ℕ, ¬ I ≤ maximalIdeal A ^ n := by
    by_contra! h
    apply hI
    apply le_antisymm _ bot_le
    have hi := le_iInf h
    simpa only [Ideal.iInf_pow_eq_bot_of_isLocalRing
      (maximalIdeal A) (maximalIdeal.isMaximal A).ne_top] using hi
  have hn0 : Nat.find he ≠ 0 := by
    intro h
    have hf := Nat.find_spec he
    simp only [h, pow_zero, Ideal.one_eq_top, le_top, not_true_eq_false] at hf
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hle : I ≤ maximalIdeal A ^ n := by
    by_contra h
    exact Nat.find_min he (by omega) h
  have hnot : ¬ I ≤ maximalIdeal A ^ (n + 1) := by
    simpa only [hn] using Nat.find_spec he
  obtain ⟨a, ha, hna⟩ := SetLike.not_le_iff_exists.mp hnot
  have ham : a ∈ Ideal.span ({y ^ n} : Set A) := by
    simpa only [hy, Ideal.span_singleton_pow] using hle ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ham
  have hb : IsUnit b := by
    by_contra hb
    have hbm : b ∈ maximalIdeal A := by
      simpa only [mem_maximalIdeal, mem_nonunits_iff] using hb
    apply hna
    rw [pow_succ]
    apply Ideal.mul_mem_mul
    · rw [hy, Ideal.span_singleton_pow]
      exact Ideal.subset_span rfl
    · exact hbm
  have hyn : y ^ n ∈ I := by
    exact (I.unit_mul_mem_iff_mem hb).mp (by simpa only [mul_comm] using ha)
  have hEq : I = Ideal.span ({y ^ n} : Set A) := by
    apply le_antisymm
    · simpa only [hy, Ideal.span_singleton_pow] using hle
    · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hyn)
  exact ⟨y ^ n, hEq⟩


end ArithCoh.Faltings.Calculus
