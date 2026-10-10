import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.RationalCompensation

/-- The signed quartic discriminant numerator. -/
def quartic (u v : ℤ) : ℤ := 4*u^4-v^4

/-- Primitive rational coordinates expressed by the integral Bezout identity. -/
def Primitive (u v : ℤ) : Prop := ∃ a b : ℤ, a*u+b*v=1

lemma primitive_odd_numerator {u w : ℤ} (h : Primitive u (2*w)) : Odd u := by
  obtain ⟨a,b,h⟩ := h
  rcases Int.even_or_odd u with he | ho
  · obtain ⟨k, hk⟩ := he
    have he : Even (a*u+b*(2*w)) := ⟨a*k+b*w, by rw [hk]; ring⟩
    rw [h] at he
    norm_num at he
  · exact ho

lemma odd_factor_nonzero {u w : ℤ} (hu : Odd u) : u^2-2*w^2≠0 := by
  have hu := Int.odd_iff.mp hu
  intro h
  have hh := congrArg (fun x : ℤ => x%2) h
  norm_num [pow_succ, Int.sub_emod, Int.mul_emod, hu] at hh

lemma odd_denominator_factor_nonzero (u v : ℤ) (hv : Odd v) : 2*u^2-v^2≠0 := by
  have hv := Int.odd_iff.mp hv
  intro h
  have hh := congrArg (fun x : ℤ => x%2) h
  norm_num [pow_succ, Int.sub_emod, Int.mul_emod, hv] at hh

lemma quartic_factor (u v : ℤ) : quartic u v=(2*u^2-v^2)*(2*u^2+v^2) := by
  unfold quartic
  ring

lemma quartic_even_factor (u w : ℤ) :
    quartic u (2*w)=4*((u^2-2*w^2)*(u^2+2*w^2)) := by
  unfold quartic
  ring

lemma odd_case_bound (u v : ℤ) (hv : Odd v) :
    u^2 ≤ |quartic u v| ∧ v^2 ≤ 4*|quartic u v| := by
  have hn := odd_denominator_factor_nonzero u v hv
  have hab : 1 ≤ |2*u^2-v^2| := by have := abs_pos.mpr hn; omega
  have hp : 0 ≤ 2*u^2+v^2 := by positivity
  rw [quartic_factor, abs_mul, abs_of_nonneg hp]
  have hb : 2*u^2+v^2 ≤ |2*u^2-v^2| *(2*u^2+v^2) := by nlinarith
  constructor <;> nlinarith [sq_nonneg u,sq_nonneg v]

lemma even_case_bound (u w : ℤ) (h : Primitive u (2*w)) :
    u^2 ≤ |(u^2-2*w^2)*(u^2+2*w^2)| ∧
    w^2 ≤ |(u^2-2*w^2)*(u^2+2*w^2)| := by
  have hn := odd_factor_nonzero (w := w) (primitive_odd_numerator h)
  have hab : 1 ≤ |u^2-2*w^2| := by have := abs_pos.mpr hn; omega
  have hp : 0 ≤ u^2+2*w^2 := by positivity
  rw [abs_mul,abs_of_nonneg hp]
  have hb : u^2+2*w^2 ≤ |u^2-2*w^2| *(u^2+2*w^2) := by nlinarith
  constructor <;> nlinarith [sq_nonneg u,sq_nonneg w]

/-- Parity-normalized odd part: no valuation hypothesis is supplied. -/
noncomputable def oddPart (u v : ℤ) : ℤ :=
  if Even v then |quartic u v|/4 else |quartic u v|

lemma oddPart_even (u w : ℤ) :
    oddPart u (2*w)=|(u^2-2*w^2)*(u^2+2*w^2)| := by
  have he : Even (2*w) := ⟨w,by ring⟩
  simp only [oddPart,if_pos he,quartic_even_factor,abs_mul]
  norm_num

lemma oddPart_odd (u v : ℤ) (hv : Odd v) : oddPart u v=|quartic u v| := by
  simp [oddPart,Int.not_even_iff_odd.mpr hv]

/-- Both parity cases give the exact rational compensation bound. -/
theorem rational_compensation (u v : ℤ) (h : Primitive u v) :
    u^2 ≤ oddPart u v ∧ v^2 ≤ 4*oddPart u v := by
  rcases Int.even_or_odd' v with ⟨w,hv|hv⟩
  · subst v
    rw [oddPart_even]
    obtain ⟨ha,hb⟩ := even_case_bound u w h
    constructor
    · exact ha
    · nlinarith
  · have ho : Odd v := ⟨w, by omega⟩
    rw [oddPart_odd u v ho]
    exact odd_case_bound u v ho

/-- The normalized part really is odd; the removed factor is exactly 4
in the even-denominator case, and 1 in the odd case. -/
theorem oddPart_is_odd (u v : ℤ) (h : Primitive u v) : Odd (oddPart u v) := by
  rcases Int.even_or_odd' v with ⟨w,hv|hv⟩
  · subst v
    rw [oddPart_even]
    have hu := Int.odd_iff.mp (primitive_odd_numerator h)
    rw [Int.odd_iff]
    have hp : ((u^2-2*w^2)*(u^2+2*w^2))%2=1 := by
      simp [Int.sub_emod,Int.add_emod,Int.mul_emod,pow_succ,hu]
    by_cases hh : 0 ≤ (u^2-2*w^2)*(u^2+2*w^2)
    · rw [abs_of_nonneg hh]; exact hp
    · rw [abs_of_neg (lt_of_not_ge hh),Int.neg_emod]; omega
  · have ho : Odd v := ⟨w, by omega⟩
    rw [oddPart_odd u v ho,Int.odd_iff]
    have hp : quartic u v%2=1 := by
      simp [quartic,Int.sub_emod,Int.mul_emod,pow_succ,Int.odd_iff.mp ho]
    by_cases hh : 0 ≤ quartic u v
    · rw [abs_of_nonneg hh]; exact hp
    · rw [abs_of_neg (lt_of_not_ge hh),Int.neg_emod]; omega

lemma pell_step (u w : ℤ) (h : u^2-2*w^2=1) :
    (3*u+4*w)^2-2*(2*u+3*w)^2=1 := by nlinarith [h]

end ArithCoh.Parshin.RationalCompensation
