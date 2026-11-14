module

public import RequestProject.Jorgenson.ForwardSphereSpinSpectrum
public import RequestProject.Jorgenson.ForwardSphereStereographic

/-!
# The d-Laplacian `2∂̄*∂̄` on `O(-1)` over `P¹` for the round metric

In the chart z with w = 1 + |z|², µ_ah = 4|dz|²/w², S = O(-1) with S² ≅ K and the
induced metric |√dz|² ∝ w: the d-Laplacian on sections f is -w ∂_z (w ∂_{z̄} f)
(the scalar analogue is -w² ∂_z∂_{z̄}, whose spectrum n(n+1) is in
ForwardSphereStereographic). On sections f = P(z, z̄) w^{-n} it acts by the
polynomial operator `Lop n` (`Lop_spec`, proved in any commutative ℂ-algebra with
derivations ∂_z, ∂_{z̄} in which w is invertible).

`Lop_Phi`: the coherent sections Φ_{k,a} = (a z̄ + 1)^{k+1} (a - z)^k w^{-(k+1)}
are eigen-sections with eigenvalue (k+1)², the spin eigenvalue used in §§5–6.
-/

@[expose] public noncomputable section

open MvPolynomial

namespace ArithCoh.Jorgenson.ForwardSphere.SpinGeometric

/-- Polynomials in the two independent variables `Z = X 0`, `Z̄ = X 1`. -/
abbrev R2 := MvPolynomial (Fin 2) ℂ

/-- `w = 1 + Z Z̄`. -/
def wt : R2 := 1 + X 0 * X 1

/-- `Q₁ = w ∂_{Z̄} P − n Z P`, so that `∂̄(P w^{-n}) = Q₁ w^{-n-1}`. -/
def Q1 (n : ℕ) (P : R2) : R2 := wt * pderiv 1 P - C (n : ℂ) * X 0 * P

/-- The polynomial form of `−w ∂_z (w ∂_{z̄} ·)` on sections `P w^{-n}`:
`2∂̄*∂̄ (P w^{-n}) = (Lop n P) w^{-n}`. -/
def Lop (n : ℕ) (P : R2) : R2 := -(wt * pderiv 0 (Q1 n P) - C (n : ℂ) * X 1 * Q1 n P)

/-- The coherent family `Φ_a = (a Z̄ + 1)^{k+1} (a − Z)^k`. -/
def Phi (k : ℕ) (a : ℂ) : R2 := (C a * X 1 + 1) ^ (k + 1) * (C a - X 0) ^ k

theorem Lop_Phi (k : ℕ) (a : ℂ) : Lop (k + 1) (Phi k a) = C (((k : ℂ) + 1) ^ 2) * Phi k a := by
  rcases k with _ | m
  · simp only [Lop, Q1, Phi, wt, zero_add, pow_one, pow_zero, mul_one, Derivation.leibniz,
      map_add, map_sub, pderiv_X, pderiv_C, Pi.single_apply, Fin.isValue, Fin.reduceEq, if_true,
      if_false, smul_eq_mul, pderiv_one, mul_zero, zero_mul, add_zero, Nat.cast_one,
      Nat.cast_zero, map_one, map_pow]
    ring
  · simp only [Lop, Q1, Phi, wt, Derivation.leibniz, Derivation.leibniz_pow, map_add, map_sub,
      pderiv_X, pderiv_C, Pi.single_apply, Fin.isValue, Fin.reduceEq, if_true, if_false,
      smul_eq_mul, pderiv_one, mul_zero, zero_mul, add_zero, zero_add, nsmul_eq_mul,
      Nat.add_sub_cancel, map_one, Derivation.map_natCast, Derivation.map_one_eq_zero]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_one, map_pow,
      ← map_natCast (C : ℂ →+* R2)]
    ring

/-! ### `Lop` computes `-w ∂_z (w ∂_{z̄} ·)` on sections `P w^{-n}`

Abstractly: in any commutative ℂ-algebra `A` with derivations `Dz, Dzb` (playing
`∂_z, ∂_{z̄}`) and elements `z, zb` with `Dz z = 1, Dz zb = 0, Dzb z = 0, Dzb zb = 1`,
if `w = 1 + z zb` has an inverse `v`, then for every polynomial `P`,
`-w Dz (w Dzb (P(z,zb) v^n)) = (Lop n P)(z,zb) v^n`. -/

section Operator

variable {A : Type*} [CommRing A] [Algebra ℂ A] (Dz Dzb : Derivation ℂ A A) (z zb : A)

/-- Evaluation of polynomials at `(z, zb)`. -/
def ev : R2 →ₐ[ℂ] A := aeval ![z, zb]

theorem ev_X0 : ev z zb (X 0) = z := by simp [ev]
theorem ev_X1 : ev z zb (X 1) = zb := by simp [ev]

theorem derivation_ev (D : Derivation ℂ A A) (i : Fin 2) (hz : D z = if i = 0 then 1 else 0)
    (hzb : D zb = if i = 1 then 1 else 0) (P : R2) :
    D (ev z zb P) = ev z zb (pderiv i P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [ev]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    fin_cases j <;> fin_cases i <;>
      simp_all [ev, pderiv_X, Pi.single_apply, Derivation.leibniz, smul_eq_mul] <;> ring

variable {z zb}

theorem Lop_spec (hz0 : Dz z = 1) (hzb0 : Dz zb = 0) (hz1 : Dzb z = 0) (hzb1 : Dzb zb = 1)
    (v : A) (hv : (1 + z * zb) * v = 1) (n : ℕ) (P : R2) :
    -((1 + z * zb) * Dz ((1 + z * zb) * Dzb (ev z zb P * v ^ n))) =
      ev z zb (Lop n P) * v ^ n := by
  have e0 := derivation_ev z zb Dz 0 (by simpa using hz0) (by simpa using hzb0)
  have e1 := derivation_ev z zb Dzb 1 (by simpa using hz1) (by simpa using hzb1)
  -- derivatives of v from (1 + z zb) v = 1
  have dv1 : Dzb v = -(z * v ^ 2) := by
    have := congrArg Dzb hv
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at this
    simp only [map_add, Derivation.map_one_eq_zero, Derivation.leibniz, hz1, hzb1, smul_eq_mul] at this
    linear_combination v * this - (Dzb v) * hv
  have dv0 : Dz v = -(zb * v ^ 2) := by
    have := congrArg Dz hv
    rw [Derivation.leibniz, Derivation.map_one_eq_zero] at this
    simp only [map_add, Derivation.map_one_eq_zero, Derivation.leibniz, hz0, hzb0, smul_eq_mul] at this
    linear_combination v * this - (Dz v) * hv
  have pv1 : ∀ m : ℕ, Dzb (v ^ (m + 1)) = -((m + 1 : ℕ) : A) * z * v ^ (m + 2) := by
    intro m; rw [Derivation.leibniz_pow, dv1]; simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring
  have pv0 : ∀ m : ℕ, Dz (v ^ (m + 1)) = -((m + 1 : ℕ) : A) * zb * v ^ (m + 2) := by
    intro m; rw [Derivation.leibniz_pow, dv0]; simp only [nsmul_eq_mul, smul_eq_mul]; push_cast; ring
  have hw : (1 + z * zb) = ev z zb wt := by simp [wt, ev]
  -- key: (1 + z zb) Dzb (P v^n) = ev (Q1 n P) v^n
  have hQ : (1 + z * zb) * Dzb (ev z zb P * v ^ n) = ev z zb (Q1 n P) * v ^ n := by
    rcases n with _ | m
    · rw [pow_zero, mul_one, mul_one, e1]; simp [Q1, wt, ev]
    · rw [Derivation.leibniz, pv1, e1]
      simp only [Q1, wt, map_sub, map_mul, map_add, map_one, smul_eq_mul, algHom_C,
        ev_X0, ev_X1, map_add, map_natCast, map_one]
      push_cast
      linear_combination (-(((m:A)+1)) * z * ev z zb P * v ^ (m+1)) * hv
  rw [hQ]
  rcases n with _ | m
  · rw [pow_zero, mul_one, mul_one, e0]; simp [Lop, wt, ev]
  · rw [Derivation.leibniz, pv0, e0]
    simp only [Lop, wt, map_sub, map_mul, map_add, map_one, map_neg, smul_eq_mul, algHom_C,
      ev_X0, ev_X1, map_add, map_natCast, map_one]
    push_cast
    linear_combination (((m:A)+1) * zb * ev z zb (Q1 (m+1) P) * v ^ (m+1)) * hv

end Operator

end ArithCoh.Jorgenson.ForwardSphere.SpinGeometric
