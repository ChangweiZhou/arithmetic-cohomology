import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.NumberTheory.Divisors

/-! # E09 step (2), local part at the cusp: the Tate curve (worker wF1)

The Tate curve over `ℤ⟦q⟧`, `y² + xy = x³ + a₄(q)x + a₆(q)` with
`a₄ = −5 Σ σ₃(n)qⁿ`, `a₆ = −Σ_n (Σ_{d∣n} (5d³ + 7d⁵)/12) qⁿ` (integral: `frrTate_twelve_dvd`).
* `frrTate_Δ_eq`: `Δ = q · u` with `u` a unit of `ℤ⟦q⟧`, `u(0) = 1`: the discriminant vanishes
  to order exactly one along the cusp `q = 0` (the boundary divisor of `M̄₁` has multiplicity 1).
* `frrTate_c₄_isUnit`: `c₄ = 1 − 48a₄ = E₄(q)` is a unit (multiplicative reduction).
* `frrTate_map_Δ_associated`: for every ring map `φ : ℤ⟦q⟧ → R` (a Tate parameter `q₀ = φ q`),
  `Δ(φ_* E) ~ φ q`; so over a DVR `v(Δ) = v(q₀)`, and `c₄(φ_* E)` is a unit.
* `frrTate_map_constantCoeff`: the fibre at `q = 0` is the nodal cubic `y² + xy = x³`;
  `frrNodalCubic_singular_iff`: over any field its only singular point is `(0, 0)`.
-/

set_option autoImplicit false
noncomputable section
open PowerSeries

namespace ArithCoh.Deligne.FRR

/-- `12 ∣ 5d³ + 7d⁵`. -/
theorem frrTate_twelve_dvd (d : ℕ) : 12 ∣ 5 * d ^ 3 + 7 * d ^ 5 := by
  have h : (5 * d ^ 3 + 7 * d ^ 5) % 12 = 0 := by
    have hd : d % 12 < 12 := Nat.mod_lt _ (by norm_num)
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mul_mod 7, Nat.pow_mod d 5]
    interval_cases d % 12 <;> norm_num
  exact Nat.dvd_of_mod_eq_zero h

/-- `(5d³ + 7d⁵)/12 ∈ ℤ`. -/
def frrTateA6Coeff (d : ℕ) : ℤ := (((5 * d ^ 3 + 7 * d ^ 5) / 12 : ℕ) : ℤ)

theorem frrTateA6Coeff_mul_twelve (d : ℕ) :
    12 * frrTateA6Coeff d = 5 * (d : ℤ) ^ 3 + 7 * (d : ℤ) ^ 5 := by
  unfold frrTateA6Coeff
  have h := Nat.mul_div_cancel' (frrTate_twelve_dvd d)
  exact_mod_cast h

/-- `a₄(q) = −5 Σ_{n ≥ 1} σ₃(n) qⁿ`. -/
def frrTateA4 : PowerSeries ℤ :=
  PowerSeries.mk fun m => -5 * ∑ d ∈ m.divisors, (d : ℤ) ^ 3

/-- `a₆(q) = −Σ_{n ≥ 1} (Σ_{d ∣ n} (5d³ + 7d⁵)/12) qⁿ`. -/
def frrTateA6 : PowerSeries ℤ :=
  PowerSeries.mk fun m => -∑ d ∈ m.divisors, frrTateA6Coeff d

/-- `12·a₆ = −(5 Σ σ₃(n)qⁿ + 7 Σ σ₅(n)qⁿ)`, coefficientwise. -/
theorem frrTateA6_coeff_mul_twelve (m : ℕ) :
    12 * coeff m frrTateA6 =
      -(5 * ∑ d ∈ m.divisors, (d : ℤ) ^ 3 + 7 * ∑ d ∈ m.divisors, (d : ℤ) ^ 5) := by
  simp only [frrTateA6, coeff_mk, mul_neg, Finset.mul_sum, frrTateA6Coeff_mul_twelve,
    Finset.sum_add_distrib]

/-- **The Tate curve** `y² + xy = x³ + a₄(q)x + a₆(q)` over `ℤ⟦q⟧`. -/
def frrTateCurve : WeierstrassCurve (PowerSeries ℤ) := ⟨1, 0, 0, frrTateA4, frrTateA6⟩

theorem frrTateA4_constantCoeff : constantCoeff frrTateA4 = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, frrTateA4, coeff_mk]; simp

theorem frrTateA6_constantCoeff : constantCoeff frrTateA6 = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, frrTateA6, coeff_mk]; simp

theorem frrTateA6_coeff_one : coeff 1 frrTateA6 = -1 := by
  rw [frrTateA6, coeff_mk]; simp [frrTateA6Coeff]

/-- `Δ = −(a₆ − a₄²) − 64a₄³ − 432a₆² + 72a₄a₆` for the Tate curve. -/
theorem frrTate_Δ_formula : frrTateCurve.Δ =
    -(frrTateA6 - frrTateA4 ^ 2) - 64 * frrTateA4 ^ 3 - 432 * frrTateA6 ^ 2 +
      72 * frrTateA4 * frrTateA6 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, frrTateCurve]
  ring

/-- **`Δ = q · u` with `u` a unit, `u(0) = 1`**: the Tate discriminant has order one at `q = 0`. -/
theorem frrTate_Δ_eq : ∃ u : PowerSeries ℤ, constantCoeff u = 1 ∧ IsUnit u ∧
    frrTateCurve.Δ = X * u := by
  obtain ⟨A, hA⟩ := X_dvd_iff.mpr frrTateA4_constantCoeff
  obtain ⟨B, hB⟩ := X_dvd_iff.mpr frrTateA6_constantCoeff
  have hB0 : constantCoeff B = -1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_succ_X_mul, ← hB, frrTateA6_coeff_one]
  refine ⟨-B + X * (A ^ 2 - 64 * X * A ^ 3 - 432 * B ^ 2 + 72 * A * B), ?_, ?_, ?_⟩
  · simp [hB0]
  · rw [isUnit_iff_constantCoeff]; simp [hB0]
  · rw [frrTate_Δ_formula, hA, hB]; ring

/-- `c₄ = 1 − 48a₄ = 1 + 240 Σ σ₃(n)qⁿ` (the `q`-expansion of `E₄`). -/
theorem frrTate_c₄_eq : frrTateCurve.c₄ = 1 - 48 * frrTateA4 := by
  simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄, frrTateCurve]; ring

theorem frrTate_c₄_isUnit : IsUnit frrTateCurve.c₄ := by
  rw [frrTate_c₄_eq, isUnit_iff_constantCoeff]; simp [frrTateA4_constantCoeff]

/-- `c₆ = −1 + 72a₄ − 864a₆ = −E₆(q)`. -/
theorem frrTate_c₆_eq : frrTateCurve.c₆ = -1 + 72 * frrTateA4 - 864 * frrTateA6 := by
  simp only [WeierstrassCurve.c₆, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    frrTateCurve]; ring

/-- **Specialisation at a Tate parameter.** For a ring map `φ : ℤ⟦q⟧ → R`, the discriminant of
`φ_* E` is associated to `q₀ = φ q` (so `v(Δ) = v(q₀)` over a DVR) and `c₄` is a unit. -/
theorem frrTate_map_Δ_associated {R : Type*} [CommRing R] (φ : PowerSeries ℤ →+* R) :
    Associated (frrTateCurve.map φ).Δ (φ X) ∧ IsUnit (frrTateCurve.map φ).c₄ := by
  obtain ⟨u, -, hu, hΔ⟩ := frrTate_Δ_eq
  refine ⟨?_, ?_⟩
  · rw [WeierstrassCurve.map_Δ, hΔ, map_mul]
    exact (associated_mul_unit_right (φ X) (φ u) (hu.map φ)).symm
  · rw [WeierstrassCurve.map_c₄]; exact frrTate_c₄_isUnit.map φ

/-- The nodal cubic `y² + xy = x³` (the fibre of the Tate curve at `q = 0`). -/
def frrNodalCubic (F : Type*) [CommRing F] : WeierstrassCurve F := ⟨1, 0, 0, 0, 0⟩

theorem frrTate_map_constantCoeff :
    frrTateCurve.map (constantCoeff : PowerSeries ℤ →+* ℤ) = frrNodalCubic ℤ := by
  simp only [frrTateCurve, frrNodalCubic, WeierstrassCurve.map, map_one, map_zero,
    frrTateA4_constantCoeff, frrTateA6_constantCoeff]

theorem frrNodalCubic_Δ (F : Type*) [CommRing F] : (frrNodalCubic F).Δ = 0 := by
  simp [frrNodalCubic, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

theorem frrNodalCubic_c₄ (F : Type*) [CommRing F] : (frrNodalCubic F).c₄ = 1 := by
  simp [frrNodalCubic, WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]

/-- **The nodal cubic has exactly one singular point, `(0, 0)`**, over every field. -/
theorem frrNodalCubic_singular_iff (F : Type*) [Field F] (x y : F) :
    ((frrNodalCubic F).toAffine.Equation x y ∧ ¬ (frrNodalCubic F).toAffine.Nonsingular x y) ↔
      (x = 0 ∧ y = 0) := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', WeierstrassCurve.Affine.equation_iff']
  simp only [frrNodalCubic, not_and, not_or, not_not]
  constructor
  · rintro ⟨he, hs⟩
    obtain ⟨h1, h2⟩ := hs he
    have hx : x = -2 * y := by linear_combination h2
    subst hx
    have h3 : y * (12 * y - 1) = 0 := by linear_combination -h1
    have h4 : y ^ 2 * (8 * y - 1) = 0 := by linear_combination he
    by_contra hy0
    have hy : y ≠ 0 := by
      intro hy; apply hy0; simp [hy]
    have e1 : 12 * y - 1 = 0 := (mul_eq_zero.mp h3).resolve_left hy
    have e2 : 8 * y - 1 = 0 := (mul_eq_zero.mp h4).resolve_left (pow_ne_zero 2 hy)
    exact one_ne_zero (α := F) (by linear_combination 2 * e1 - 3 * e2)
  · rintro ⟨rfl, rfl⟩
    exact ⟨by ring, fun _ => ⟨by ring, by ring⟩⟩

end ArithCoh.Deligne.FRR
