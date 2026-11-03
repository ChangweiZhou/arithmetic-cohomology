import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
import Mathlib.Tactic

/-! Invariants of the actual companion Weierstrass model. No minimality or
conductor assertion is inferred from these polynomial identities alone. -/
set_option autoImplicit false
namespace ArithCoh.Parshin.SzpiroShadow
variable {R : Type*} [CommRing R]

def companion (t : R) : WeierstrassCurve R where
  a₁ := 0
  a₂ := 0
  a₃ := 0
  a₄ := -4*t
  a₆ := 1

def picardDelta (t : R) : R := 256*t^3-27

lemma companion_c4 (t : R) : (companion t).c₄=192*t := by
  simp [companion,WeierstrassCurve.c₄,WeierstrassCurve.b₂,WeierstrassCurve.b₄];ring
lemma companion_c6 (t : R) : (companion t).c₆=(-864:R) := by
  simp [companion,WeierstrassCurve.c₆,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆];ring
lemma companion_delta (t : R) : (companion t).Δ=16*picardDelta t := by
  simp [companion,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
    WeierstrassCurve.b₆,WeierstrassCurve.b₈,picardDelta];ring

lemma companion_integral_point (t : R) : (1:R)^2=(0:R)^3-4*t*0+1 := by ring

lemma delta_positive (t : ℤ) (ht : 1≤t) : 0<picardDelta t := by
  have hpow : 1≤t^3 := by nlinarith [sq_nonneg (t-1),sq_nonneg t]
  unfold picardDelta;nlinarith

lemma bad_prime_not_dvd_parameter (t : ℤ) (p : ℕ) (hp : p.Prime) (h5 : 5≤p)
    (hd : (p:ℤ) ∣ picardDelta t) : ¬(p:ℤ) ∣ t := by
  intro ht
  have hleft : (p:ℤ) ∣ 256*t^3 := dvd_mul_of_dvd_right (dvd_pow ht (by decide : 3≠0)) _
  have h27 : (p:ℤ) ∣ 27 := by
    convert dvd_sub hleft hd using 1 <;> unfold picardDelta <;> ring
  have hn : p ∣ 27 := by exact_mod_cast h27
  have h3 : p ∣ 3 := hp.dvd_of_dvd_pow (n:=3) (by norm_num;exact hn)
  have := Nat.le_of_dvd (by decide : 0<3) h3
  omega
section Field
variable {K : Type*} [Field K] [CharZero K]

lemma companion_isElliptic (t : K) (hd : picardDelta t≠0) : (companion t).IsElliptic := by
  constructor
  rw [companion_delta]
  exact (mul_ne_zero (by norm_num) hd).isUnit

lemma companion_j (t : K) [(companion t).IsElliptic] (hd : picardDelta t≠0) :
    (companion t).j=442368*t^3/picardDelta t := by
  simp only [WeierstrassCurve.j,Units.val_inv_eq_inv_val,WeierstrassCurve.coe_Δ',
    companion_c4,companion_delta]
  field_simp
  ring
end Field
end ArithCoh.Parshin.SzpiroShadow
