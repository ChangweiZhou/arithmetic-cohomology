import Mathlib.NumberTheory.Height.Basic
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Tactic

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
Theorem 6.2.

Over a number field we also prove the converse "`d_∞(x, y) = 0` ⇒ `x y⁻¹`
is torsion" (Kronecker's theorem): `logHeight₁ x = 0` forces `|x|_v ≤ 1` at
every place (`abv_le_one_of_mulHeight₁_eq_one`), so `x` is an algebraic
integer all of whose conjugates lie in the closed unit disc, and Mathlib's
`NumberField.Embeddings.pow_eq_one_of_norm_le_one` applies
(`exists_pow_eq_one_of_logHeight₁_eq_zero`, `dInf_eq_zero_iff_torsion`).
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

/-! ### Kronecker: `h(x) = 0` forces `|x|_v ≤ 1` at every place -/

/-- If `mulHeight₁ x = 1` then `|x|_v ≤ 1` at every archimedean place. -/
theorem arch_abv_le_one_of_mulHeight₁_eq_one {x : K} (hx : mulHeight₁ x = 1)
    {v : AbsoluteValue K ℝ} (hv : v ∈ archAbsVal (K := K)) : v x ≤ 1 := by
  classical
  rw [mulHeight₁_eq] at hx
  have hA : 1 ≤ ((archAbsVal (K := K)).erase v |>.map fun v ↦ max (v x) 1).prod :=
    Multiset.one_le_prod_map fun _ _ ↦ le_max_right ..
  have hF : 1 ≤ ∏ᶠ v : nonarchAbsVal (K := K), max (v.val x) 1 :=
    one_le_finprod fun _ ↦ le_max_right ..
  rw [← Multiset.prod_map_erase (f := fun v : AbsoluteValue K ℝ ↦ max (v x) 1) hv] at hx
  have h0 : 0 ≤ max (v x) 1 := le_trans zero_le_one (le_max_right _ _)
  have : max (v x) 1 ≤ 1 := by
    by_contra hlt
    push_neg at hlt
    have h1 : 1 < max (v x) 1 * ((archAbsVal (K := K)).erase v |>.map
        fun v ↦ max (v x) 1).prod := by nlinarith
    nlinarith
  exact (le_max_left _ _).trans this

/-- If `mulHeight₁ x = 1` then `|x|_v ≤ 1` at every nonarchimedean place. -/
theorem nonarch_abv_le_one_of_mulHeight₁_eq_one {x : K} (hx : mulHeight₁ x = 1)
    (v : nonarchAbsVal (K := K)) : v.val x ≤ 1 := by
  classical
  rw [mulHeight₁_eq] at hx
  have hA : 1 ≤ ((archAbsVal (K := K)).map fun v ↦ max (v x) 1).prod :=
    Multiset.one_le_prod_map fun _ _ ↦ le_max_right ..
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hfin := mulSupport_max_abv_finite x
  rw [← mul_finprod_cond_ne v hfin] at hx
  have hR : 1 ≤ ∏ᶠ (w : nonarchAbsVal (K := K)) (_ : w ≠ v), max (w.val x) 1 :=
    one_le_finprod fun _ ↦ one_le_finprod fun _ ↦ le_max_right ..
  have : max (v.val x) 1 ≤ 1 := by
    by_contra hlt
    push_neg at hlt
    have h1 : 1 < max (v.val x) 1 *
        ∏ᶠ (w : nonarchAbsVal (K := K)) (_ : w ≠ v), max (w.val x) 1 := by nlinarith
    nlinarith
  exact (le_max_left _ _).trans this

theorem mulHeight₁_eq_one_of_logHeight₁_eq_zero {x : K} (h : logHeight₁ x = 0) :
    mulHeight₁ x = 1 := by
  rw [logHeight₁_eq_log_mulHeight₁] at h
  have := Real.exp_log (mulHeight₁_pos x)
  rw [h, Real.exp_zero] at this
  exact this.symm

section NumberField

open NumberField

variable {F : Type*} [Field F] [NumberField F]

/-- **Kronecker's theorem** in height form: a nonzero `x` in a number field
with `h(x) = 0` is a root of unity. -/
theorem exists_pow_eq_one_of_logHeight₁_eq_zero {x : F} (hx0 : x ≠ 0)
    (h : logHeight₁ x = 0) : ∃ n : ℕ, 0 < n ∧ x ^ n = 1 := by
  have h1 := mulHeight₁_eq_one_of_logHeight₁_eq_zero h
  -- integrality: `|x|_v ≤ 1` at every finite place
  have hint : IsIntegral ℤ x := by
    have hv : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 F),
        v.valuation F x ≤ 1 := by
      intro v
      have hle := nonarch_abv_le_one_of_mulHeight₁_eq_one h1
        ⟨(FinitePlace.mk v).val, (FinitePlace.mk v).isFinitePlace⟩
      change FinitePlace.mk v x ≤ 1 at hle
      rw [FinitePlace.mk_apply, FinitePlace.norm_def, RingOfIntegers.HeightOneSpectrum.adicAbv_def] at hle
      exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff (RingOfIntegers.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mp
        (by exact_mod_cast hle)
    obtain ⟨y, hy⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one
      (R := 𝓞 F) F x hv
    rw [← hy]
    exact RingOfIntegers.isIntegral_coe y
  -- every conjugate lies in the closed unit disc
  have harch : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 1 := by
    intro φ
    have hmem : (InfinitePlace.mk φ).val ∈ archAbsVal (K := F) :=
      mem_multisetInfinitePlace.mpr (InfinitePlace.mk φ).isInfinitePlace
    have := arch_abv_le_one_of_mulHeight₁_eq_one h1 hmem
    rwa [show (InfinitePlace.mk φ).val x = ‖φ x‖ from InfinitePlace.apply φ x] at this
  obtain ⟨n, hn, hxn⟩ := Embeddings.pow_eq_one_of_norm_le_one F ℂ hx0 hint harch
  exact ⟨n, hn, hxn⟩

variable {n : ℕ}

/-- (1), Kronecker half: over a number field, `d_∞(x, y) = 0` forces
`x y⁻¹` to be torsion. -/
theorem torsion_of_dInf_eq_zero (x y : Fin n → Fˣ) (h : dInf x y = 0) :
    ∃ m : ℕ, 0 < m ∧ (x * y⁻¹) ^ m = 1 := by
  set z := x * y⁻¹
  have hz : ∀ i, logHeight₁ ((z i : Fˣ) : F) = 0 := by
    have hsum : ∑ i, logHeight₁ ((z i : Fˣ) : F) = 0 := h
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => zero_le_logHeight₁ _).mp hsum i
      (Finset.mem_univ i)
  choose m hm hzm using fun i => exists_pow_eq_one_of_logHeight₁_eq_zero (z i).ne_zero (hz i)
  refine ⟨∏ i, m i, Finset.prod_pos fun i _ => hm i, funext fun i => ?_⟩
  obtain ⟨k, hk⟩ : m i ∣ ∏ j, m j := Finset.dvd_prod_of_mem m (Finset.mem_univ i)
  apply Units.ext
  simp only [Pi.pow_apply, Pi.one_apply, Units.val_pow_eq_pow_val, Units.val_one]
  rw [hk, pow_mul, hzm i, one_pow]

/-- **Zhang §6, property (1) of `d_∞`** over a number field:
`d_∞(x, y) = 0` iff `x y⁻¹` is torsion. -/
theorem dInf_eq_zero_iff_torsion (x y : Fin n → Fˣ) :
    dInf x y = 0 ↔ ∃ m : ℕ, 0 < m ∧ (x * y⁻¹) ^ m = 1 :=
  ⟨torsion_of_dInf_eq_zero x y, fun ⟨_, hm, h⟩ => dInf_eq_zero_of_torsion x y hm h⟩

end NumberField

end ArithCoh.Zhang
