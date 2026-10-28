import Mathlib.NumberTheory.Height.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Zhang (1992), §6: the distance `d_∞` on `𝔾_mⁿ`

Zhang, *Positive line bundles on arithmetic surfaces*, Ann. of Math. 136
(1992), §6 defines the height `h_∞` on `ℙ¹(ℚ̄)` by
`h_∞(x₀, x₁) = [K:ℚ]⁻¹ ∑_p ∑_σ log max(|σx₀|_p, |σx₁|_p)`, its product on
`𝔾_mⁿ`, and the function `d_∞(x, y) = h_∞(x y⁻¹)`, and states that
`d_∞` is a *semipositive distance function*:

1. `d_∞(x, y) ≥ 0`, and `d_∞(x, y) = 0` iff `x y⁻¹` is torsion,
2. `d_∞(x, y) + d_∞(y, z) ≥ d_∞(x, z)`,
3. `d_∞(x, y) = d_∞(y, x)`.

We work over a fixed field `K` with an admissible family of absolute
values (Mathlib's `Height.AdmissibleAbsValues`, e.g. any number field) and
use Mathlib's logarithmic height `Height.logHeight₁`. For a number field
this is `[K:ℚ]` times Zhang's normalized height, so all statements below
are unaffected by the normalization. We prove (2), (3), nonnegativity, the
"torsion ⇒ 0" half of (1), `d_∞(x, x) = 0` and translation invariance,
which is the identity `d_∞(p, q) = d_∞(q p⁻¹, 1)` used in the proof of
Theorem 6.2. The converse "`d_∞(x, y) = 0` ⇒ torsion" is Kronecker's
theorem and is NOT proved here.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Zhang

open Height AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

theorem max_abv_mul_one_le {R : Type*} [Semiring R] (v : AbsoluteValue R ℝ) (x y : R) :
    max (v (x * y)) 1 ≤ max (v x) 1 * max (v y) 1 := by
  rw [map_mul]
  have hx : 1 ≤ max (v x) 1 := le_max_right _ _
  have hy : 1 ≤ max (v y) 1 := le_max_right _ _
  refine max_le ?_ (by nlinarith)
  exact mul_le_mul (le_max_left _ _) (le_max_left _ _) (v.nonneg y) (by linarith)

theorem mulSupport_max_abv_finite (x : K) :
    (fun v : nonarchAbsVal (K := K) ↦ max (v.val x) 1).mulSupport.Finite := by
  rcases eq_or_ne x 0 with rfl | hx
  · convert Set.finite_empty
    ext v
    simp
  · refine (mulSupport_finite hx).subset fun v hv => ?_
    simp only [Function.mem_mulSupport] at hv ⊢
    intro h1
    exact hv (by rw [h1, max_self])

/-- Submultiplicativity of the multiplicative height. -/
theorem mulHeight₁_mul_le (x y : K) :
    mulHeight₁ (x * y) ≤ mulHeight₁ x * mulHeight₁ y := by
  simp only [mulHeight₁_eq]
  have harch : (archAbsVal.map fun v : AbsoluteValue K ℝ ↦ max (v (x * y)) 1).prod ≤
      (archAbsVal.map fun v : AbsoluteValue K ℝ ↦ max (v x) 1).prod *
        (archAbsVal.map fun v : AbsoluteValue K ℝ ↦ max (v y) 1).prod := by
    rw [← Multiset.prod_map_mul]
    exact Multiset.prod_map_le_prod_map₀ _ _ (fun _ _ => by positivity)
      fun v _ => max_abv_mul_one_le v x y
  have hfin : (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (x * y)) 1) ≤
      (∏ᶠ v : nonarchAbsVal (K := K), max (v.val x) 1) *
        ∏ᶠ v : nonarchAbsVal (K := K), max (v.val y) 1 := by
    rw [← finprod_mul_distrib (mulSupport_max_abv_finite x)
      (mulSupport_max_abv_finite y)]
    refine finprod_le_finprod (mulSupport_max_abv_finite _) (fun _ => by positivity)
      ?_ fun v => max_abv_mul_one_le v.val x y
    exact ((mulSupport_max_abv_finite x).union (mulSupport_max_abv_finite y)).subset
      (Function.mulSupport_mul _ _)
  have h1 : 0 ≤ (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (x * y)) 1) :=
    finprod_nonneg fun _ => by positivity
  have h2 : 0 ≤ (archAbsVal.map fun v : AbsoluteValue K ℝ ↦ max (v x) 1).prod *
      (archAbsVal.map fun v : AbsoluteValue K ℝ ↦ max (v y) 1).prod :=
    mul_nonneg (Multiset.prod_map_nonneg fun _ _ => by positivity)
      (Multiset.prod_map_nonneg fun _ _ => by positivity)
  calc _ ≤ ((archAbsVal.map fun v : AbsoluteValue K ℝ ↦ max (v x) 1).prod *
        (archAbsVal.map fun v : AbsoluteValue K ℝ ↦ max (v y) 1).prod) *
        ((∏ᶠ v : nonarchAbsVal (K := K), max (v.val x) 1) *
          ∏ᶠ v : nonarchAbsVal (K := K), max (v.val y) 1) :=
        mul_le_mul harch hfin h1 h2
    _ = _ := by ring

/-- Subadditivity of the logarithmic height. -/
theorem logHeight₁_mul_le (x y : K) :
    logHeight₁ (x * y) ≤ logHeight₁ x + logHeight₁ y := by
  simp only [logHeight₁_eq_log_mulHeight₁]
  rw [← Real.log_mul (mulHeight₁_ne_zero x) (mulHeight₁_ne_zero y)]
  exact Real.log_le_log (mulHeight₁_pos _) (mulHeight₁_mul_le x y)

variable {n : ℕ}

/-- The height `h_∞` on `𝔾_mⁿ(K) = (Kˣ)ⁿ`: the sum of the coordinate
heights (the height of the product metric on `(ℙ¹)ⁿ`). -/
def hInf (x : Fin n → Kˣ) : ℝ := ∑ i, logHeight₁ ((x i : Kˣ) : K)

/-- Zhang's `d_∞(x, y) = h_∞(x y⁻¹)`. -/
def dInf (x y : Fin n → Kˣ) : ℝ := hInf (x * y⁻¹)

theorem hInf_nonneg (x : Fin n → Kˣ) : 0 ≤ hInf x :=
  Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _

theorem hInf_one : hInf (1 : Fin n → Kˣ) = 0 := by
  simp [hInf, logHeight₁_one]

theorem hInf_inv (x : Fin n → Kˣ) : hInf x⁻¹ = hInf x := by
  simp only [hInf, Pi.inv_apply, Units.val_inv_eq_inv_val, logHeight₁_inv]

theorem hInf_mul_le (x y : Fin n → Kˣ) : hInf (x * y) ≤ hInf x + hInf y := by
  simp only [hInf, Pi.mul_apply, Units.val_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => logHeight₁_mul_le _ _

theorem hInf_pow (x : Fin n → Kˣ) (m : ℕ) : hInf (x ^ m) = m * hInf x := by
  simp only [hInf, Pi.pow_apply, Units.val_pow_eq_pow_val, logHeight₁_pow,
    Finset.mul_sum]

/-- (1), first half: `d_∞ ≥ 0`. -/
theorem dInf_nonneg (x y : Fin n → Kˣ) : 0 ≤ dInf x y := hInf_nonneg _

theorem dInf_self (x : Fin n → Kˣ) : dInf x x = 0 := by
  simp [dInf, hInf_one]

/-- (3): symmetry. -/
theorem dInf_comm (x y : Fin n → Kˣ) : dInf x y = dInf y x := by
  rw [dInf, dInf, ← hInf_inv (y * x⁻¹), mul_inv_rev, inv_inv]

/-- (2): the triangle inequality. -/
theorem dInf_triangle (x y z : Fin n → Kˣ) : dInf x z ≤ dInf x y + dInf y z := by
  have : x * z⁻¹ = (x * y⁻¹) * (y * z⁻¹) := by group
  rw [dInf, this]
  exact hInf_mul_le _ _

/-- Translation invariance: `d_∞(x z, y z) = d_∞(x, y)`; in particular
`d_∞(p, q) = d_∞(q p⁻¹, 1)` as used in the proof of Theorem 6.2. -/
theorem dInf_mul_right (x y z : Fin n → Kˣ) : dInf (x * z) (y * z) = dInf x y := by
  have : x * z * (y * z)⁻¹ = x * y⁻¹ := by group
  rw [dInf, dInf, this]

theorem dInf_eq_hInf (p q : Fin n → Kˣ) : dInf p q = hInf (q * p⁻¹) := by
  rw [dInf_comm, dInf]

/-- (1), torsion half: if `x y⁻¹` is torsion then `d_∞(x, y) = 0`. -/
theorem dInf_eq_zero_of_torsion (x y : Fin n → Kˣ) {m : ℕ} (hm : 0 < m)
    (htors : (x * y⁻¹) ^ m = 1) : dInf x y = 0 := by
  have h := hInf_pow (x * y⁻¹) m
  rw [htors, hInf_one] at h
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have : (m : ℝ) * dInf x y = 0 := by rw [dInf]; linarith
  rcases mul_eq_zero.mp this with h' | h'
  · exact absurd h' hmR.ne'
  · exact h'

end ArithCoh.Zhang
