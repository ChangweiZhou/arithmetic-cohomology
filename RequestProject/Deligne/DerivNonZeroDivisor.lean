import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A06 M12: a derivation with `D t` a unit makes `t` a non-zero-divisor

`R` a Noetherian local `k`-algebra, `char k = 0`, `D : Der_k(R, R)`, `t ∈ 𝔪` with `D t` a unit.
* `mem_smul_tors`: every `t`-power torsion element lies in `(t) • J`, `J = {z | ∃ n, tⁿ z = 0}`
  (induction on `n`, applying `D` to `tⁿ⁺¹ z = 0`; uses `n + 1` invertible);
* `eq_zero_of_mul_eq_zero`: `t z = 0 → z = 0` (`J = t J`, Nakayama);
* `exists_der_unit`: a basis of `Ω_{R/k}` and residue field `k` give such `D`, `t`.
-/

noncomputable section
universe u
namespace ArithCoh.Deligne.A06.TF
open IsLocalRing

variable {k : Type u} [Field k] [CharZero k] {R : Type u} [CommRing R] [Algebra k R]

/-- The `t`-power torsion ideal `{z | ∃ n, tⁿ z = 0}`. -/
def tors (t : R) : Ideal R where
  carrier := {z | ∃ n : ℕ, t ^ n * z = 0}
  add_mem' := by
    rintro a b ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    calc t ^ (n + m) * (a + b) = t ^ m * (t ^ n * a) + t ^ n * (t ^ m * b) := by ring
      _ = 0 := by rw [hn, hm]; ring
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro c z ⟨n, hn⟩
    exact ⟨n, by rw [smul_eq_mul, mul_left_comm, hn, mul_zero]⟩

omit [CharZero k] in
lemma natCast_isUnit' (n : ℕ) (h0 : ((n + 1 : ℕ) : k) ≠ 0) : IsUnit ((n + 1 : ℕ) : R) := by
  have h : ((n + 1 : ℕ) : R) = algebraMap k R ((n + 1 : ℕ) : k) := by simp
  rw [h]
  exact (IsUnit.mk0 _ h0).map _

variable (D : Derivation k R R) (t : R)

omit [CharZero k] in
lemma pow_succ_D (n : ℕ) (z : R) (hz : t ^ (n + 1) * z = 0) :
    t ^ n * (((n + 1 : ℕ) : R) * D t * z + t * D z) = 0 := by
  have h := congrArg D hz
  rw [Derivation.leibniz, Derivation.leibniz_pow, map_zero] at h
  simp only [smul_eq_mul, Nat.add_sub_cancel, nsmul_eq_mul] at h
  linear_combination h

/-- **Key step**: if `D t` is a unit, every `t`-power-torsion element lies in `(t) • tors t`. -/
lemma mem_smul_tors (hu : IsUnit (D t)) (n : ℕ) :
    ∀ z : R, t ^ n * z = 0 → z ∈ (Ideal.span {t}) • (tors t : Submodule R R) := by
  induction n with
  | zero => intro z hz; simp at hz; simp [hz]
  | succ n ih =>
    intro z hz
    have hw := ih _ (pow_succ_D D t n z hz)
    have hDz : D z ∈ tors t := ⟨n + 2, by
      have := congrArg (t * ·) (pow_succ_D D t n z hz)
      simp only [mul_zero] at this
      linear_combination this - ((n + 1 : ℕ) : R) * D t * hz⟩
    have htDz : t * D z ∈ (Ideal.span {t}) • (tors t : Submodule R R) :=
      Submodule.smul_mem_smul (Ideal.mem_span_singleton_self t) hDz
    have hz' : (((n + 1 : ℕ) : R) * D t) * z ∈ (Ideal.span {t}) • (tors t : Submodule R R) := by
      have := Submodule.sub_mem _ hw htDz
      simpa using this
    obtain ⟨v, hv⟩ := ((natCast_isUnit' (k := k) n (by exact_mod_cast Nat.succ_ne_zero n)).mul hu).exists_left_inv
    have := Submodule.smul_mem _ v hz'
    change v * (((n + 1 : ℕ) : R) * D t * z) ∈ _ at this
    rwa [← mul_assoc, hv, one_mul] at this
    -- [smul_eq_mul, ← mul_assoc, hv, one_mul] at this

variable [IsNoetherianRing R] [IsLocalRing R]

/-- **A derivation with `D t` a unit makes `t ∈ 𝔪` a non-zero-divisor** (Noetherian local
`k`-algebra, `char k = 0`): the `t`-power torsion `J` satisfies `J = t J`, so `J = 0` by Nakayama. -/
theorem eq_zero_of_mul_eq_zero (ht : t ∈ maximalIdeal R) (hu : IsUnit (D t)) {z : R}
    (hz : t * z = 0) : z = 0 := by
  have hJ : (tors t : Submodule R R) = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {t}) _
      (IsNoetherian.noetherian _) (fun z hz => ?_) ?_
    · obtain ⟨n, hn⟩ := hz; exact mem_smul_tors D t hu n z hn
    · rw [Ideal.span_le, Set.singleton_subset_iff, jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact ht
  have : z ∈ (tors t : Submodule R R) := ⟨1, by simpa using hz⟩
  rw [hJ] at this
  exact this

omit [CharZero k] [IsNoetherianRing R] in
/-- From a basis of `Ω_{R/k}` (local `R`, residue field `k`): a derivation `D = ⟨b i, d ·⟩` and
`t ∈ 𝔪` with `D t` a unit. -/
theorem exists_der_unit (hres : ∀ r : R, ∃ c : k, r - algebraMap k R c ∈ maximalIdeal R)
    {ι : Type*} (b : Module.Basis ι R Ω[R⁄k]) (i : ι) :
    ∃ (D : Derivation k R R) (t : R), t ∈ maximalIdeal R ∧ IsUnit (D t) := by
  let D : Derivation k R R := (b.coord i).compDer (KaehlerDifferential.D k R)
  obtain ⟨r, hr⟩ : ∃ r, D r ∉ maximalIdeal R := by
    by_contra! H
    let N : Submodule R Ω[R⁄k] := Submodule.comap (b.coord i) (maximalIdeal R)
    have hN : N = ⊤ := by
      rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation k R, Submodule.span_le]
      rintro _ ⟨r, rfl⟩; exact H r
    have h1 : b.coord i (b i) ∈ maximalIdeal R := Submodule.mem_comap.mp (hN ▸ Submodule.mem_top : b i ∈ N)
    rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h1
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  obtain ⟨c, hc⟩ := hres r
  refine ⟨D, _, hc, ?_⟩
  rw [map_sub, Derivation.map_algebraMap, sub_zero]
  exact notMem_maximalIdeal.mp hr

end ArithCoh.Deligne.A06.TF
