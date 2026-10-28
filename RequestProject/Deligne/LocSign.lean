import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Signs of locally constant degrees

For a commutative ring `R`, degrees of graded lines over `Spec R` are locally constant functions
`d : Spec R → ℤ` (Deligne 4.1: `a ∈ Γ(S, ℤ)`). The Koszul sign `(-1)^d` is the unit
`sgn d = 1 − 2e`, where `e` is the idempotent cutting out the clopen set `{d odd}`.
* `sgn_add`: `sgn (d + d') = sgn d * sgn d'`;
* `sgn_congr`: `sgn d` depends only on the parity of `d`;
* `sgn_const`: `sgn (const n) = (-1)^n`;
* `sgn_mul_self`: `sgn d * sgn d = 1`.
-/

noncomputable section

open PrimeSpectrum

namespace ArithCoh.Deligne

variable {R : Type*} [CommRing R]

/-- Locally constant integer degrees on `Spec R`. -/
abbrev LocDeg (R : Type*) [CommRing R] := LocallyConstant (PrimeSpectrum R) ℤ

/-- The set where `d` is odd. -/
def oddSet (d : LocDeg R) : Set (PrimeSpectrum R) := {p | Odd (d p)}

lemma isClopen_oddSet (d : LocDeg R) : IsClopen (oddSet d) := by
  refine ⟨?_, d.isLocallyConstant {n : ℤ | Odd n}⟩
  rw [← isOpen_compl_iff]
  exact d.isLocallyConstant {n : ℤ | Odd n}ᶜ

/-- The idempotent of `{d odd}`. -/
def sgnIdem (d : LocDeg R) : R :=
  Classical.choose (exists_idempotent_basicOpen_eq_of_isClopen (isClopen_oddSet d))

lemma sgnIdem_spec (d : LocDeg R) :
    IsIdempotentElem (sgnIdem d) ∧ oddSet d = basicOpen (sgnIdem d) :=
  Classical.choose_spec (exists_idempotent_basicOpen_eq_of_isClopen (isClopen_oddSet d))

lemma sgnIdem_eq {d : LocDeg R} {e : R} (he : IsIdempotentElem e)
    (h : ∀ p : PrimeSpectrum R, Odd (d p) ↔ e ∉ p.asIdeal) : sgnIdem d = e := by
  apply basicOpen_injOn_isIdempotentElem (sgnIdem_spec d).1 he
  apply SetLike.ext'
  rw [← (sgnIdem_spec d).2]
  ext p
  exact h p

lemma mem_oddSet_iff (d : LocDeg R) (p : PrimeSpectrum R) :
    Odd (d p) ↔ sgnIdem d ∉ p.asIdeal := by
  have := congrArg (p ∈ ·) (sgnIdem_spec d).2
  simpa [oddSet] using this

/-- **The sign** `(-1)^d` as a unit. -/
def sgn (d : LocDeg R) : Rˣ where
  val := 1 - 2 * sgnIdem d
  inv := 1 - 2 * sgnIdem d
  val_inv := by
    have h : sgnIdem d * sgnIdem d = sgnIdem d := (sgnIdem_spec d).1
    linear_combination 4 * h
  inv_val := by
    have h : sgnIdem d * sgnIdem d = sgnIdem d := (sgnIdem_spec d).1
    linear_combination 4 * h

lemma sgn_val (d : LocDeg R) : ((sgn d : Rˣ) : R) = 1 - 2 * sgnIdem d := rfl

lemma idem_mem_or {e : R} (he : IsIdempotentElem e) (p : PrimeSpectrum R) :
    e ∈ p.asIdeal ∨ 1 - e ∈ p.asIdeal := by
  apply p.isPrime.mem_or_mem
  have : e * (1 - e) = 0 := by rw [mul_sub, mul_one, he.eq, sub_self]
  rw [this]; exact p.asIdeal.zero_mem

lemma not_mem_iff_one_sub_mem {e : R} (he : IsIdempotentElem e) (p : PrimeSpectrum R) :
    e ∉ p.asIdeal ↔ 1 - e ∈ p.asIdeal := by
  constructor
  · intro h; exact (idem_mem_or he p).resolve_left h
  · intro h h'
    apply p.isPrime.ne_top
    rw [Ideal.eq_top_iff_one]
    have := p.asIdeal.add_mem h h'
    simpa using this

lemma sgn_add (d d' : LocDeg R) : sgn (d + d') = sgn d * sgn d' := by
  set e := sgnIdem d
  set e' := sgnIdem d'
  have he : IsIdempotentElem e := (sgnIdem_spec d).1
  have he' : IsIdempotentElem e' := (sgnIdem_spec d').1
  have hx : IsIdempotentElem (e + e' - 2 * e * e') := by
    have h1 : e * e = e := he
    have h2 : e' * e' = e' := he'
    unfold IsIdempotentElem
    linear_combination (1 + 4 * (e' * e' - e')) * h1 + h2
  have key : sgnIdem (d + d') = e + e' - 2 * e * e' := by
    apply sgnIdem_eq hx
    intro p
    rw [LocallyConstant.add_apply, Int.odd_add, ← Int.not_odd_iff_even, mem_oddSet_iff d p,
      mem_oddSet_iff d' p, not_not]
    show (e ∉ p.asIdeal ↔ e' ∈ p.asIdeal) ↔ _
    rcases idem_mem_or he p with h1 | h1 <;> rcases idem_mem_or he' p with h2 | h2
    · have : e + e' - 2 * e * e' ∈ p.asIdeal := by
        have := p.asIdeal.add_mem h1 (p.asIdeal.sub_mem h2 (p.asIdeal.mul_mem_left (2 * e) h2))
        convert this using 1; ring
      simp only [h1, h2, not_true_eq_false, this, iff_false, iff_true]
    · have h2' : e' ∉ p.asIdeal := (not_mem_iff_one_sub_mem he' p).mpr h2
      have : e + e' - 2 * e * e' ∉ p.asIdeal := by
        intro hx
        apply h2'
        have := p.asIdeal.sub_mem hx (p.asIdeal.sub_mem h1
          (p.asIdeal.mul_mem_right (2 * e') h1))
        convert this using 1; ring
      simp only [h1, h2', not_true_eq_false, not_false_eq_true, this]
    · have h1' : e ∉ p.asIdeal := (not_mem_iff_one_sub_mem he p).mpr h1
      have : e + e' - 2 * e * e' ∉ p.asIdeal := by
        intro hx
        apply h1'
        have := p.asIdeal.sub_mem hx (p.asIdeal.sub_mem h2
          (p.asIdeal.mul_mem_left (2 * e) h2))
        convert this using 1; ring
      simp only [h1', h2, not_true_eq_false, not_false_eq_true, this]
    · have h1' : e ∉ p.asIdeal := (not_mem_iff_one_sub_mem he p).mpr h1
      have h2' : e' ∉ p.asIdeal := (not_mem_iff_one_sub_mem he' p).mpr h2
      have : e + e' - 2 * e * e' ∈ p.asIdeal := by
        have := p.asIdeal.add_mem h1 (p.asIdeal.sub_mem h2 (p.asIdeal.mul_mem_left (2 * (1 - e)) h2))
        convert this using 1; ring
      simp only [h1', h2', not_false_eq_true, this, not_true_eq_false, iff_false, iff_true]
  ext
  simp only [sgn_val, Units.val_mul, key]
  ring

/-- `sgn d` depends only on the parity of `d`. -/
lemma sgn_congr {d d' : LocDeg R} (h : ∀ p, Odd (d p) ↔ Odd (d' p)) : sgn d = sgn d' := by
  have : sgnIdem d = sgnIdem d' := by
    apply sgnIdem_eq (sgnIdem_spec d').1
    intro p
    rw [h p, mem_oddSet_iff]
  ext
  rw [sgn_val, sgn_val, this]

lemma sgn_of_even {d : LocDeg R} (h : ∀ p, Even (d p)) : sgn d = 1 := by
  have : sgnIdem d = 0 := by
    apply sgnIdem_eq IsIdempotentElem.zero
    intro p
    simp only [Submodule.zero_mem, not_true_eq_false, iff_false, Int.not_odd_iff_even]
    exact h p
  ext
  rw [sgn_val, this]; simp

lemma sgn_mul_self (d : LocDeg R) : sgn d * sgn d = 1 := by
  rw [← sgn_add]
  apply sgn_of_even
  intro p
  simp only [LocallyConstant.add_apply]
  exact ⟨d p, rfl⟩

lemma sgn_const (n : ℤ) : sgn (LocallyConstant.const (PrimeSpectrum R) n) = (-1) ^ n := by
  rcases Int.even_or_odd n with hn | hn
  · rw [sgn_of_even (fun p => by simpa using hn), hn.neg_one_zpow]
  · have : sgnIdem (LocallyConstant.const (PrimeSpectrum R) n) = 1 := by
      apply sgnIdem_eq IsIdempotentElem.one
      intro p
      simp only [LocallyConstant.coe_const, Function.const_apply, hn, true_iff]
      exact p.isPrime.ne_top ∘ (Ideal.eq_top_iff_one _).mpr
    have hm : ((-1 : Rˣ)) ^ n = -1 := by
      obtain ⟨k, rfl⟩ := hn
      rw [zpow_add, zpow_one, zpow_mul, show ((-1 : Rˣ)) ^ (2 : ℤ) = 1 by
        rw [zpow_two, neg_one_mul, neg_neg], one_zpow, one_mul]
    rw [hm]
    ext
    rw [sgn_val, this]; simp; norm_num

lemma sgn_sq (d : LocDeg R) : sgn (d * d) = sgn d :=
  sgn_congr fun p => by simp [LocallyConstant.mul_apply, Int.odd_mul]

end ArithCoh.Deligne
