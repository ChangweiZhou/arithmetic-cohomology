
import Iut.SourceFaithful.Algebra.ThetaAutomorphy
import Iut.SourceFaithful.Algebra.NormalizationQuotient

/-!
# Periodic normalization quotients of the actual theta series (Lean/Mathlib 4.28 scratch)

Built on `Iut.SourceFaithful.Algebra.ThetaAutomorphy` (the transparent series `theta`, `doubled`) and
`Iut.SourceFaithful.Algebra.NormalizationQuotient` (generic group/field algebra).  For units `p u : Kˣ`
and naturals `N k`:

* `F p N u = doubled p u / doubled (p ^ N) u ^ N`,
* `lam p N k u = doubled (p ^ (N * k)) u ^ k / doubled (p ^ N) u`.

Main results:

* `F_periodic` : `F p N (p ^ N * u) = F p N u`.
* `lam_periodic` : `lam p N k (p ^ (N * k) * u) = lam p N k u`.
* `F_eq_F_mul_lam_pow` : `F p N u = F p (N * k) u * lam p N k u ^ N`,
  assuming only `doubled (p ^ (N * k)) u ≠ 0`.
* `lam_cocycle` : `lam p N (k * j) u = lam p (N * k) j u ^ k * lam p N k u`,
  assuming only `doubled (p ^ (N * k)) u ≠ 0`.
* `root_coordinate_series` : `s ^ (N * k) = F p (N * k) u → (s ^ k * lam p N k u) ^ N = F p N u`,
  assuming only `doubled (p ^ (N * k)) u ≠ 0`.
* `*_via_units` : the same three identities obtained by instantiating the generic
  commutative-group lemmas of `NormalizationQuotient` at `G := Kˣ` (these need every theta
  value occurring in the identity to be nonzero, which is a stronger hypothesis).

Automorphy factors.  For the numerator `doubled p` the shift `u ↦ p ^ N * u` is the shift by
`p ^ m` with `m = N`, factor `(-1)^N p^(-N²) u^(-2N)`; for the denominator
`doubled (p ^ N)` (half-period `π = p ^ N`, series parameter `q_N = π ^ 2 = p ^ (2N)`) the same
shift is the *unit* shift by `π ^ 1`, factor `-π⁻¹ u⁻²`, whose `N`-th power is again
`(-1)^N p^(-N²) u^(-2N)` (`shift_factor_pow`).  The denominator factor is computed from the
half-period `π = p ^ N` (it contains `π⁻¹ = p^(-N)`, so `(π⁻¹)^N = p^(-N²)`), not from the
series parameter `q_N = π ^ 2 = p ^ (2N)` (which would give the wrong `p^(-2N²)`).

Positivity of `N`, `k`, `j` is never used, so it is not assumed.

Caveat (zero-division convention).  Lean defines `x / 0 = 0`.  The periodicity statements
`F_periodic` and `lam_periodic` hold with no nonvanishing hypothesis at all (only the
automorphy factor, a product of unit powers, must be nonzero, which is automatic).  At zeros of
the denominator theta value they are equalities `0 = 0` of junk values.  These scalar
identities therefore do **not** prove geometric regularity of the quotients, that they are
units, or anything about algebraicity.
-/

noncomputable section

namespace Iut.SourceFaithful.Algebra.ThetaAutomorphy

variable {K : Type*} [NormedField K]

/-- Normalization quotient `F(p, N, u) = doubled(p, u) / doubled(p ^ N, u) ^ N`. -/
noncomputable def F (p : Kˣ) (N : ℕ) (u : Kˣ) : K := doubled p u / doubled (p ^ N) u ^ N

/-- Comparison quotient `lam(p, N, k, u) = doubled(p ^ (N * k), u) ^ k / doubled(p ^ N, u)`. -/
noncomputable def lam (p : Kˣ) (N k : ℕ) (u : Kˣ) : K :=
  doubled (p ^ (N * k)) u ^ k / doubled (p ^ N) u

/-- The automorphy factor of `doubled P` under `u ↦ P ^ k * u` (`k : ℕ`) equals the `k`-th
power of the factor of `doubled (P ^ k)` under its unit shift `u ↦ P ^ k * u`. -/
theorem shift_factor_pow (P u : Kˣ) (k : ℕ) :
    (-(((P ^ k : Kˣ) : K))⁻¹ * ((u : K) ^ 2)⁻¹) ^ k =
      (-1 : K) ^ (k : ℤ) * (P : K) ^ (-((k : ℤ) * k)) * (u : K) ^ (-2 * (k : ℤ)) := by
  have h1 : (P : K) ^ (-((k : ℤ) * k)) = ((P : K) ^ (k * k))⁻¹ := by
    rw [← Nat.cast_mul, zpow_neg, zpow_natCast]
  have h2 : (u : K) ^ (-2 * (k : ℤ)) = ((u : K) ^ (2 * k))⁻¹ := by
    rw [neg_mul, zpow_neg, show (2 : ℤ) * k = ((2 * k : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast]
  rw [h1, h2, zpow_natCast]
  push_cast
  rw [mul_pow, neg_pow, inv_pow, inv_pow, ← pow_mul, ← pow_mul]

/-- Unit shift of `doubled (p ^ M)` by its own half-period `p ^ M`. -/
theorem doubled_unit_shift (p u : Kˣ) (M : ℕ) :
    doubled (p ^ M) (p ^ M * u) =
      (-(((p ^ M : Kˣ) : K))⁻¹ * ((u : K) ^ 2)⁻¹) * doubled (p ^ M) u := by
  have := doubled_shift_one (p ^ M) u
  rw [zpow_one] at this
  rw [this]
  ring

/-- Shift of `doubled P` by `P ^ k`, `k : ℕ`, with the factor written as in
`shift_factor_pow`. -/
theorem doubled_nat_shift (P u : Kˣ) (k : ℕ) :
    doubled P (P ^ k * u) =
      (-(((P ^ k : Kˣ) : K))⁻¹ * ((u : K) ^ 2)⁻¹) ^ k * doubled P u := by
  have := doubled_shift P u (k : ℤ)
  rw [zpow_natCast] at this
  rw [this, shift_factor_pow]

theorem shift_factor_ne_zero (P u : Kˣ) :
    (-((P : K))⁻¹ * ((u : K) ^ 2)⁻¹) ≠ 0 := by
  have := P.ne_zero
  have := u.ne_zero
  simp_all

/-- Periodicity of `F` under `u ↦ p ^ N * u`, derived by reusing
`NormalizationQuotient.quotient_invariant`. -/
theorem F_periodic (p : Kˣ) (N : ℕ) (u : Kˣ) : F p N (p ^ N * u) = F p N u := by
  unfold F
  exact NormalizationQuotient.quotient_invariant (doubled p) (doubled (p ^ N))
    (fun u => -(((p ^ N : Kˣ) : K))⁻¹ * ((u : K) ^ 2)⁻¹) (fun u => p ^ N * u) N u
    (doubled_nat_shift p u N) (doubled_unit_shift p u N) (shift_factor_ne_zero _ u)

/-- Periodicity of `lam` under `u ↦ p ^ (N * k) * u`. -/
theorem lam_periodic (p : Kˣ) (N k : ℕ) (u : Kˣ) :
    lam p N k (p ^ (N * k) * u) = lam p N k u := by
  unfold lam
  have hnum := doubled_unit_shift p u (N * k)
  have hden := doubled_nat_shift (p ^ N) u k
  rw [← pow_mul] at hden
  rw [hnum, hden, mul_pow, mul_div_mul_left _ _ (pow_ne_zero k (shift_factor_ne_zero _ u))]

/-- `F(p, N) = F(p, N k) * lam(p, N, k) ^ N`, for the actual series.
Only `doubled (p ^ (N * k)) u ≠ 0` is needed. -/
theorem F_eq_F_mul_lam_pow (p : Kˣ) (N k : ℕ) (u : Kˣ)
    (h : doubled (p ^ (N * k)) u ≠ 0) :
    F p N u = F p (N * k) u * lam p N k u ^ N := by
  unfold F lam
  rw [div_pow, ← pow_mul, Nat.mul_comm k N, div_mul_div_comm, mul_comm (doubled p u),
    mul_div_mul_left _ _ (pow_ne_zero _ h)]

/-- Cocycle/transitivity of `lam` for the actual series.
Only `doubled (p ^ (N * k)) u ≠ 0` is needed. -/
theorem lam_cocycle (p : Kˣ) (N k j : ℕ) (u : Kˣ)
    (h : doubled (p ^ (N * k)) u ≠ 0) :
    lam p N (k * j) u = lam p (N * k) j u ^ k * lam p N k u := by
  unfold lam
  rw [← Nat.mul_assoc, div_pow, ← pow_mul, Nat.mul_comm j k, div_mul_div_comm,
    mul_comm (doubled (p ^ (N * k * j)) u ^ (k * j)),
    mul_div_mul_left _ _ (pow_ne_zero _ h)]

/-- Root coordinate for the actual series: an `(N k)`-th root `s` of `F(p, N k)` yields the
`N`-th root `s ^ k * lam(p, N, k)` of `F(p, N)`.
Only `doubled (p ^ (N * k)) u ≠ 0` is needed. -/
theorem root_coordinate_series (p : Kˣ) (N k : ℕ) (u : Kˣ) (s : K)
    (h : doubled (p ^ (N * k)) u ≠ 0) (hs : s ^ (N * k) = F p (N * k) u) :
    (s ^ k * lam p N k u) ^ N = F p N u := by
  rw [F_eq_F_mul_lam_pow p N k u h, ← hs, mul_pow, ← pow_mul, Nat.mul_comm k N]

/-! ### Explicit field-to-units instantiation of the generic group lemmas -/

section ViaUnits

variable (p : Kˣ) (N k : ℕ) (u : Kˣ)

/-- `F` at a unit-valued instantiation coincides with the generic `normF` in `Kˣ`. -/
theorem F_eq_normF (hT : doubled p u ≠ 0) (hd : doubled (p ^ N) u ≠ 0) :
    F p N u = ((NormalizationQuotient.normF (Units.mk0 _ hT) (Units.mk0 _ hd) N : Kˣ) : K) := by
  simp [F, NormalizationQuotient.normF]

/-- `lam` at a unit-valued instantiation coincides with the generic `normLambda` in `Kˣ`. -/
theorem lam_eq_normLambda (hd : doubled (p ^ N) u ≠ 0) (hdk : doubled (p ^ (N * k)) u ≠ 0) :
    lam p N k u =
      ((NormalizationQuotient.normLambda (Units.mk0 _ hd) (Units.mk0 _ hdk) k : Kˣ) : K) := by
  simp [lam, NormalizationQuotient.normLambda]

/-- `F_eq_F_mul_lam_pow` obtained from `NormalizationQuotient.F_eq_F_mul_lambda_pow` at
`G := Kˣ`, with the actual theta values substituted. -/
theorem F_eq_F_mul_lam_pow_via_units (hT : doubled p u ≠ 0) (hd : doubled (p ^ N) u ≠ 0)
    (hdk : doubled (p ^ (N * k)) u ≠ 0) :
    F p N u = F p (N * k) u * lam p N k u ^ N := by
  rw [F_eq_normF p N u hT hd, F_eq_normF p (N * k) u hT hdk, lam_eq_normLambda p N k u hd hdk,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    ← NormalizationQuotient.F_eq_F_mul_lambda_pow]

/-- `lam_cocycle` obtained from `NormalizationQuotient.normLambda_transitivity` at
`G := Kˣ`, with the actual theta values substituted. -/
theorem lam_cocycle_via_units (j : ℕ) (hd : doubled (p ^ N) u ≠ 0)
    (hdk : doubled (p ^ (N * k)) u ≠ 0) (hdkj : doubled (p ^ (N * k * j)) u ≠ 0) :
    lam p N (k * j) u = lam p (N * k) j u ^ k * lam p N k u := by
  have hdkj' : doubled (p ^ (N * (k * j))) u ≠ 0 := by rwa [← Nat.mul_assoc]
  have e1 : lam p N (k * j) u =
      ((NormalizationQuotient.normLambda (Units.mk0 _ hd) (Units.mk0 _ hdkj) (k * j) : Kˣ) :
        K) := by
    simp [lam, NormalizationQuotient.normLambda, Nat.mul_assoc]
  rw [e1, lam_eq_normLambda p (N * k) j u hdk hdkj, lam_eq_normLambda p N k u hd hdk,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul,
    ← NormalizationQuotient.normLambda_transitivity]

/-- `root_coordinate_series` obtained from `NormalizationQuotient.root_coordinate` at
`G := Kˣ`, with the actual theta values substituted (here the root `s` is a unit). -/
theorem root_coordinate_series_via_units (s : Kˣ) (hT : doubled p u ≠ 0)
    (hd : doubled (p ^ N) u ≠ 0) (hdk : doubled (p ^ (N * k)) u ≠ 0)
    (hs : (s : K) ^ (N * k) = F p (N * k) u) :
    ((s : K) ^ k * lam p N k u) ^ N = F p N u := by
  have hs' : s ^ (N * k) = NormalizationQuotient.normF (Units.mk0 _ hT) (Units.mk0 _ hdk)
      (N * k) := by
    ext
    rw [Units.val_pow_eq_pow_val, hs, F_eq_normF p (N * k) u hT hdk]
  rw [F_eq_normF p N u hT hd, lam_eq_normLambda p N k u hd hdk,
    ← NormalizationQuotient.root_coordinate _ _ _ s N k hs']
  push_cast
  rfl

end ViaUnits

end Iut.SourceFaithful.Algebra.ThetaAutomorphy
