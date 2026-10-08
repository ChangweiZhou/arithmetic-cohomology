import RequestProject.Parshin.IterationTwelve.Polynomial
import RequestProject.Parshin.MovingQuartic.SimpleRootLift
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
namespace ArithCoh.Parshin.IterationTwelve
open Polynomial
open ArithCoh.Parshin.MovingQuartic
open scoped BigOperators Function

theorem pullback_degree_le : primitivePolynomial.natDegree≤30 := by
  unfold primitivePolynomial
  apply natDegree_sum_le_of_forall_le
  intro i hi
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem pullback_top_coefficient : primitivePolynomial.coeff 30=67108864 := by
  norm_num [primitivePolynomial,primitiveCoefficients,candidateCoefficients,
    Fin.sum_univ_succ,coeff_C_mul_X_pow]

/-- The degree argument genuinely quantifies over every prime above 30. -/
theorem large_prime_nonroot {p : ℕ} (hp : p.Prime) (hlarge : 30<p) :
    ∃ r : ℕ, r<p ∧ ¬(p:ℤ)∣primitivePolynomial.eval r := by
  letI : Fact p.Prime := ⟨hp⟩
  let q : Polynomial (ZMod p) := primitivePolynomial.map (Int.castRingHom (ZMod p))
  have htwo : (2:ZMod p)≠0 := by
    intro hz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd (2:ℤ) p).mp (by simpa using hz)
    have hd' : p∣2 := by exact_mod_cast hd
    have := Nat.le_of_dvd (by norm_num : 0<2) hd'
    omega
  have htop : q.coeff 30=(2:ZMod p)^26 := by
    dsimp [q]
    rw [coeff_map, pullback_top_coefficient]
    norm_num
  have hq : q≠0 := by
    intro hz
    have := pow_ne_zero 26 htwo
    rw [← htop,hz,coeff_zero] at this
    exact this rfl
  have hdeg : q.natDegree≤30 := natDegree_map_le.trans pullback_degree_le
  have hcard : (q.natDegree : Cardinal)<Cardinal.mk (ZMod p) := by
    rw [Cardinal.mk_fintype, ZMod.card]
    exact_mod_cast lt_of_le_of_lt hdeg hlarge
  obtain ⟨r,hr⟩ := exists_eval_ne_zero_of_natDegree_lt_card q hq hcard
  haveI : NeZero p := ⟨hp.ne_zero⟩
  refine ⟨r.val, ZMod.val_lt r, ?_⟩
  intro hd
  have hz : ((primitivePolynomial.eval (r.val:ℤ):ℤ):ZMod p)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  have he : q.eval r=((primitivePolynomial.eval (r.val:ℤ):ℤ):ZMod p) := by
    dsimp [q]
    rw [eval_map]
    have hcast : ((r.val:ℤ):ZMod p)=r := by simp
    conv_lhs => rw [← hcast]
    exact eval₂_at_apply _ _
  exact hr (he.trans hz)

theorem every_prime_nonroot {p : ℕ} (hp : p.Prime) :
    ∃ r : ℕ, r<p ∧ ¬(p:ℤ)∣primitivePolynomial.eval r := by
  by_cases hlarge : 30<p
  · exact large_prime_nonroot hp hlarge
  have hsmall : p≤30 := by omega
  have cases : p=2 ∨ p=3 ∨ p=5 ∨ p=7 ∨ p=11 ∨ p=13 ∨ p=17 ∨ p=19 ∨ p=23 ∨ p=29 := by
    interval_cases p <;> norm_num at hp
    all_goals norm_num
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨1,by norm_num,?_⟩
    norm_num [primitivePolynomial,primitiveCoefficients,candidateCoefficients,eval_finset_sum,Fin.sum_univ_succ]
  all_goals
    refine ⟨0,by norm_num,?_⟩
    norm_num [primitivePolynomial,primitiveCoefficients,candidateCoefficients,eval_finset_sum,Fin.sum_univ_succ]

/-- General CRT construction for any prescribed polynomial nonroots.
The returned integral congruences retain the residues for later local use. -/
theorem progression_for_residues (S : Finset ℕ) (hS : ∀ p∈S, p.Prime)
    (r : S → ℕ) (hroot : ∀ p : S, ¬(p.val:ℤ)∣primitivePolynomial.eval (r p)) :
    ∃ a M : ℕ, 0<M ∧ ∀ n : ℕ, n≤a+M*n ∧
      (∀ p : S, (p.val:ℤ)∣(a+M*n:ℕ)-(r p:ℤ)) ∧
      ∀ p∈S, ¬(p:ℤ)∣primitivePolynomial.eval (a+M*n) := by
  let moduli : S → ℕ := fun p => p.val
  have hm : ∀ p∈(Finset.univ:Finset S), moduli p≠0 :=
    fun p _ => (hS p.val p.property).ne_zero
  have hc : Set.Pairwise (Finset.univ:Finset S) (Nat.Coprime on moduli) := by
    intro p hp q hq hpq
    apply (Nat.coprime_primes (hS p.val p.property) (hS q.val q.property)).mpr
    exact fun h => hpq (Subtype.ext h)
  let a := Nat.chineseRemainderOfFinset r moduli Finset.univ hm hc
  let M : ℕ := ∏ p : S, moduli p
  have hM : 0<M := Finset.prod_pos fun p _ => (hS p.val p.property).pos
  refine ⟨a.val,M,hM,?_⟩
  intro n
  have hcong : ∀ p : S, (p.val:ℤ)∣(a.val+M*n:ℕ)-(r p:ℤ) := by
    intro p
    have ha : Nat.ModEq p.val a.val (r p) := a.property p (Finset.mem_univ p)
    have hdM : p.val∣M := Finset.dvd_prod_of_mem moduli (Finset.mem_univ p)
    have hbase : (p.val:ℤ)∣(a.val:ℤ)-(r p:ℤ) := ha.symm.dvd
    have hmul : (p.val:ℤ)∣(M:ℤ)*(n:ℤ) :=
      (by exact_mod_cast hdM : (p.val:ℤ)∣(M:ℤ)).mul_right _
    have h := dvd_add hbase hmul
    convert h using 1 <;> push_cast <;> ring
  refine ⟨by nlinarith,hcong,?_⟩
  intro p hp hz
  let t : S := ⟨p,hp⟩
  have hdiff := polynomial_congruent primitivePolynomial (hcong t)
  push_cast at hdiff
  have h := dvd_sub hz hdiff
  apply hroot t
  convert h using 1 <;> ring

/-- A positive, unbounded progression avoids every prime in any specified
finite set of primes. No unknown geometric exceptional set is manufactured. -/
theorem avoiding_progression (S : Finset ℕ) (hS : ∀ p∈S, p.Prime) :
    ∃ a M : ℕ, 0<M ∧ ∀ n : ℕ, n≤a+M*n ∧
      ∀ p∈S, ¬(p:ℤ)∣primitivePolynomial.eval (a+M*n) := by
  have hw : ∀ p : S, ∃ r : ℕ, r<p.val ∧ ¬(p.val:ℤ)∣primitivePolynomial.eval r :=
    fun p => every_prime_nonroot (hS p.val p.property)
  choose r hr hroot using hw
  obtain ⟨a,M,hM,h⟩ := progression_for_residues S hS r hroot
  exact ⟨a,M,hM,fun n => ⟨(h n).1,(h n).2.2⟩⟩

/-- Nonroots can simultaneously be chosen with exactly the dyadic and
five-adic residues required by the proposed geometric construction. -/
theorem prescribed_nonroot {p : ℕ} (hp : p.Prime) :
    ∃ r : ℕ, r<p ∧ ¬(p:ℤ)∣primitivePolynomial.eval r ∧
      (p=2 → r=1) ∧ (p=5 → r=0) := by
  by_cases htwo : p=2
  · subst p
    refine ⟨1,by norm_num,?_,by simp,by simp⟩
    norm_num [primitivePolynomial,primitiveCoefficients,candidateCoefficients,
      eval_finset_sum,Fin.sum_univ_succ]
  by_cases hfive : p=5
  · subst p
    refine ⟨0,by norm_num,?_,by simp,by simp⟩
    norm_num [primitivePolynomial,primitiveCoefficients,candidateCoefficients,
      eval_finset_sum,Fin.sum_univ_succ]
  obtain ⟨r,hr,hroot⟩ := every_prime_nonroot hp
  exact ⟨r,hr,hroot,by simp [htwo],by simp [hfive]⟩

/-- Any given finite prime set containing 2 and 5 admits one unbounded
progression of polynomial nonroots with k≡1 mod 2 and k≡0 mod 5.
This asserts integral congruences, not stable reduction of the curve. -/
theorem node_friendly_progression (S : Finset ℕ) (hS : ∀ p∈S, p.Prime)
    (h2 : 2∈S) (h5 : 5∈S) :
    ∃ a M : ℕ, 0<M ∧ ∀ n : ℕ, n≤a+M*n ∧
      (2:ℤ)∣(a+M*n:ℕ)-1 ∧ (5:ℤ)∣(a+M*n:ℕ) ∧
      ∀ p∈S, ¬(p:ℤ)∣primitivePolynomial.eval (a+M*n) := by
  have hw : ∀ p : S, ∃ r : ℕ, r<p.val ∧ ¬(p.val:ℤ)∣primitivePolynomial.eval r ∧
      (p.val=2 → r=1) ∧ (p.val=5 → r=0) :=
    fun p => prescribed_nonroot (hS p.val p.property)
  choose r hr hroot htwo hfive using hw
  obtain ⟨a,M,hM,h⟩ := progression_for_residues S hS r hroot
  refine ⟨a,M,hM,?_⟩
  intro n
  have hd2 := (h n).2.1 ⟨2,h2⟩
  have hd5 := (h n).2.1 ⟨5,h5⟩
  rw [htwo ⟨2,h2⟩ rfl] at hd2
  rw [hfive ⟨5,h5⟩ rfl] at hd5
  exact ⟨(h n).1,hd2,by simpa using hd5,(h n).2.2⟩

end ArithCoh.Parshin.IterationTwelve
