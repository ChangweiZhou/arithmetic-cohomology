module
public import RequestProject.Parshin.Tangential.Chart
public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.MvPolynomial.Funext
set_option autoImplicit false
@[expose] public section
noncomputable section
namespace ArithCoh.Parshin.Tangential
open Polynomial

/-- The normal order is deduced from the smooth stable model and frame
orders, rather than supplied as a discriminant exponent. -/
theorem normal_order {q δ i j ν : ℝ} (hδ : δ = 0) (hi : i = ν) (hj : j = 3*ν)
    (hdefect : q = δ+9*j+i) : q = 28*ν := by linarith

/-- Dense good-branch coefficient specializations promote the local order
certificate to universal coefficient vanishing. Density is the standard
nonempty-open polynomial identity principle, not a residual-polynomial input. -/
theorem generic_coefficient_vanishing {Good : (Fin 15 → ℚ) → Prop}
    (hdense : ∀ f : MvPolynomial (Fin 15) ℚ,
      (∀ h, Good h → MvPolynomial.eval h f = 0) → f = 0)
    (T : Polynomial (MvPolynomial (Fin 15) ℚ))
    (horder : ∀ h, Good h → ∀ k < 28,
      MvPolynomial.eval h ((expand _ 2 T).coeff k) = 0) :
    ∀ k < 14, T.coeff k = 0 := by
  intro k hk
  apply hdense
  intro h hh
  have he := horder h hh (2*k) (by omega)
  rw [coeff_expand_mul' (by norm_num)] at he
  exact he

/-- Universal integral divisibility is proved in any coefficient ring.
`T` is the discriminant of q² − S H, before substituting S=s². -/
theorem initial_factorization {R : Type*} [CommRing R] (T : Polynomial R)
    (hbelow : ∀ k < 14, T.coeff k = 0) :
    ∃ B : Polynomial R, expand R 2 T = X^28*expand R 2 B ∧ B.coeff 0 = T.coeff 14 := by
  obtain ⟨B,hB⟩ := X_pow_dvd_iff.mpr hbelow
  refine ⟨B,?_,?_⟩
  · rw [hB,map_mul,map_pow,expand_X]
    ring
  · have h := congrArg (fun f : Polynomial R => f.coeff 14) hB
    dsimp at h
    rw [coeff_X_pow_mul'] at h
    simpa using h.symm

theorem square_completion {R : Type*} [CommRing R] [Invertible (2:R)] (q s h k : R) :
    q^2-s^2*(h+q*k) = (q-s^2*⅟(2:R)*k)^2-s^2*(h+s^2*(⅟(2:R))^2*k^2) := by
  have h2 : (2:R)*⅟(2:R) = 1 := mul_invOf_self 2
  linear_combination (s^2*q*k)*h2

/-- The UFD support theorem for the irreducible reduced binary discriminant
supplies a scalar times a power. Degree and one actual calibration determine
that power and scalar; no calibrated identity is an input. -/
theorem initial_identification {X : Type*} {lead disc : X → ℚ} {base : X}
    (hsupport : ∃ c : ℚ, ∃ k : ℕ, (∀ x, lead x = c*(disc x)^k) ∧ 14 = 14*k)
    (hlead : lead base = 2^36) (hdisc : disc base = 2^24) :
    ∀ x, lead x = 2^12*disc x := by
  obtain ⟨c,k,hfactor,hdegree⟩ := hsupport
  have hk : k = 1 := by omega
  subst k
  simp only [pow_one] at hfactor
  have hc := hfactor base
  rw [hlead,hdisc] at hc
  have hc' : c = 2^12 := by norm_num at hc ⊢; linarith
  intro x; rw [hfactor x,hc']

/-- An identity of integral coefficient polynomials follows from its
characteristic-zero image; no division in the integer ring is used. -/
theorem integral_identity_transfer {σ : Type*} {f g : MvPolynomial σ ℤ}
    (h : MvPolynomial.map (Int.castRingHom ℚ) f = MvPolynomial.map (Int.castRingHom ℚ) g) : f = g := by
  exact MvPolynomial.map_injective (Int.castRingHom ℚ) (Int.castRingHom ℚ).injective_int h

/-- Klein's formula in the plane frame becomes a coefficient of order two
in the actual stable determinant frame β=s³α. -/
theorem stable_modular_coefficient {K : Type*} [Field K] {s D B : K} (hs : s ≠ 0)
    (hD : D = s^28*B) : -D^2/s^54 = -s^2*B^2 := by
  rw [hD]; field_simp <;> ring

/-- Assemble universal normal divisibility and the calibrated binary initial
form from the explicitly named realization inputs. The restriction polynomial
and the residual polynomial are constructed, rather than supplied. -/
theorem universal_initial {Good : (Fin 15 → ℚ) → Prop}
    (hdense : ∀ f : MvPolynomial (Fin 15) ℚ,
      (∀ h, Good h → MvPolynomial.eval h f = 0) → f = 0)
    (T : Polynomial (MvPolynomial (Fin 15) ℚ))
    (horder : ∀ h, Good h → ∀ k < 28,
      MvPolynomial.eval h ((expand _ 2 T).coeff k) = 0)
    (hinvariant : ∀ h k, MvPolynomial.eval (h+conicMultiple k) (T.coeff 14) =
      MvPolynomial.eval h (T.coeff 14))
    (D8 : (Fin 9 → ℚ) → ℚ) (base : Fin 9 → ℚ)
    (hsupport : ∃ c : ℚ, ∃ k : ℕ,
      (∀ b, MvPolynomial.eval (lift8 b) (T.coeff 14) = c*(D8 b)^k) ∧ 14 = 14*k)
    (hlead : MvPolynomial.eval (lift8 base) (T.coeff 14) = 2^36)
    (hdisc : D8 base = 2^24) :
    ∃ B : Polynomial (MvPolynomial (Fin 15) ℚ),
      expand _ 2 T = X^28*expand _ 2 B ∧
      ∀ h, MvPolynomial.eval h (B.coeff 0) = 2^12*D8 (restrict4 h) := by
  obtain ⟨B,hB,hconstant⟩ := initial_factorization T (generic_coefficient_vanishing hdense T horder)
  refine ⟨B,hB,?_⟩
  intro h
  rw [hconstant]
  have hd : MvPolynomial.eval h (T.coeff 14) =
      MvPolynomial.eval (lift8 (restrict4 h)) (T.coeff 14) := by
    calc MvPolynomial.eval h (T.coeff 14) =
         MvPolynomial.eval (lift8 (restrict4 h)+conicMultiple (remainder4 h)) (T.coeff 14) :=
           congrArg (fun t => MvPolynomial.eval t (T.coeff 14)) (lift_decomposition h)
         _ = MvPolynomial.eval (lift8 (restrict4 h)) (T.coeff 14) := hinvariant _ _
  rw [hd]
  exact initial_identification hsupport hlead hdisc _

end ArithCoh.Parshin.Tangential
