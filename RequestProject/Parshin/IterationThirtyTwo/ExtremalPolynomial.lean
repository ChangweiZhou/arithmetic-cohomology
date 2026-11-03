import Mathlib.Tactic
import Mathlib.Algebra.Polynomial.Derivative

/-! General polynomial cover identities from a genuine recurrence.
No rational map degree or geometric ramification theorem is supplied. -/
set_option autoImplicit false
noncomputable section
open Polynomial
namespace ArithCoh.Parshin.IterationThirtyTwo
variable {R : Type*} [CommRing R]

def coverPair (c : R) : ℕ → R[X]×R[X]
  | 0 => (1,0)
  | d+1 => (X*(coverPair c d).1+C c*(coverPair c d).2,
      (coverPair c d).1+X*(coverPair c d).2)
def coverU (c : R) (d : ℕ) : R[X] := (coverPair c d).1
def coverV (c : R) (d : ℕ) : R[X] := (coverPair c d).2

@[simp] theorem coverU_zero (c : R) : coverU c 0=1 := rfl
@[simp] theorem coverV_zero (c : R) : coverV c 0=0 := rfl
@[simp] theorem coverU_succ (c : R) (d : ℕ) :
    coverU c (d+1)=X*coverU c d+C c*coverV c d := rfl
@[simp] theorem coverV_succ (c : R) (d : ℕ) :
    coverV c (d+1)=coverU c d+X*coverV c d := rfl

theorem cover_norm (c : R) (d : ℕ) :
    (coverU c d)^2-C c*(coverV c d)^2=(X^2-C c)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [coverU_succ,coverV_succ,pow_succ (X^2-C c) d,← ih]
    ring

/-- The split identities prove the fractional-linear power conjugacy by
cross multiplication, including points at which a denominator vanishes. -/
theorem cover_split {a c : R} (ha : a^2=c) (d : ℕ) :
    coverU c d+C a*coverV c d=(X+C a)^d ∧
    coverU c d-C a*coverV c d=(X-C a)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [coverU_succ,coverV_succ,pow_succ,pow_succ,← ih.1,← ih.2]
    have hh : (C a : R[X])^2=C c := by rw [← map_pow,ha]
    constructor <;> linear_combination -(coverV c d)*hh

theorem cover_power_conjugacy {a c : R} (ha : a^2=c) (d : ℕ) :
    (coverU c d-C a*coverV c d)*(X+C a)^d=
      (coverU c d+C a*coverV c d)*(X-C a)^d := by
  rw [(cover_split ha d).1,(cover_split ha d).2]
  ring

/-- No common geometric zero in any extension field where 2a is nonzero.
This supplies the actual root-level coprimality obstruction for every d. -/
theorem cover_no_common_zero {K : Type*} [Field K] {a c x : K}
    (ha : a^2=c) (h2a : 2*a≠0) (d : ℕ) :
    ¬((coverU c d).eval x=0 ∧ (coverV c d).eval x=0) := by
  rintro ⟨hu,hv⟩
  have hs := cover_split ha d
  have hp := congrArg (Polynomial.eval x) hs.1
  have hm := congrArg (Polynomial.eval x) hs.2
  simp [hu,hv] at hp hm
  have hp0 : x+a=0 := eq_zero_of_pow_eq_zero hp.symm
  have hm0 : x-a=0 := eq_zero_of_pow_eq_zero hm.symm
  apply h2a
  linear_combination hp0-hm0

def coverWronskian (c : R) (d : ℕ) : R[X] :=
  (coverU c d).derivative*coverV c d-coverU c d*(coverV c d).derivative

theorem cover_wronskian_succ (c : R) (d : ℕ) :
    coverWronskian c (d+1)=
      (coverU c d)^2-C c*(coverV c d)^2+(X^2-C c)*coverWronskian c d := by
  simp [coverWronskian,coverU_succ,coverV_succ]
  ring

/-- The actual derivative numerator for every degree, not sampled covers. -/
theorem cover_wronskian (c : R) (d : ℕ) :
    coverWronskian c d=C (d:R)*(X^2-C c)^(d-1) := by
  induction d with
  | zero => simp [coverWronskian]
  | succ d ih =>
    by_cases hd : d=0
    · subst d
      simp [coverWronskian]
    · have he : (X^2-C c)*(X^2-C c)^(d-1)=(X^2-C c)^d := by
        rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤d)]
      rw [cover_wronskian_succ,cover_norm,ih]
      simp only [Nat.cast_add,Nat.cast_one,map_add,map_one,Nat.add_sub_cancel]
      linear_combination (C (d:R))*he

/-- Exact critical-point support of the constructed derivative numerator.
This is a polynomial theorem; no scheme-level ramification divisor is assumed. -/
theorem cover_critical_support {K : Type*} [Field K] [CharZero K]
    (c x : K) {d : ℕ} (hd : 1<d) :
    (coverWronskian c d).eval x=0 ↔ x^2=c := by
  rw [cover_wronskian]
  simp only [eval_mul,eval_C,eval_pow,eval_sub,eval_X,mul_eq_zero]
  have hn : (d:K)≠0 := Nat.cast_ne_zero.mpr (by omega)
  rw [or_iff_right hn]
  constructor
  · intro h
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h)
  · intro h
    rw [h,sub_self,zero_pow (by omega : d-1≠0)]

/-- A genuine rational parametrization identity, including cleared denominators. -/
theorem pell_parameter_polynomial (m : R) :
    (-m^2+4*m-2)^2-2*(m^2-2*m+2)^2+(m^2-2)^2=0 := by ring

theorem pell_parameter_identity {K : Type*} [Field K] (m : K)
    (hm : m^2-2≠0) :
    ((-m^2+4*m-2)/(m^2-2))^2-2*((m^2-2*m+2)/(m^2-2))^2+1=0 := by
  field_simp
  ring

end ArithCoh.Parshin.IterationThirtyTwo
