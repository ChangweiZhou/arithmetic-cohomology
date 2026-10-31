module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Existence of the decaying solution of `v'' = (a² + q) v` at `s = -∞` (Volterra / Bielecki)

Let `a ≥ 0` and `q : ℝ → ℝ` be continuous with `|q t| ≤ C e^{2t}` on all of `ℝ`. Write
`v = e^{as} y`; then `v'' = (a² + q) v` iff `y'' + 2a y' = q y`, i.e. `(e^{2as} y')' = e^{2as} q y`.
The solution with `y → 1`, `y' → 0` at `-∞` is the fixed point of the Volterra operator

  `y ↦ 1 + ∫_{-∞}^s W[y]`,   `W[y](r) = e^{-2ar} ∫_{-∞}^r e^{2at} q(t) y(t) dt`.

It is a contraction (factor `1/4`) for the **Bielecki weight** `ω(t) = exp(K e^{2t})`, `K = C + 1`:
we work on `z = y/ω ∈ ℝ →ᵇ ℝ` and use `∫_{-∞}^r e^{2t} ω = (ω(r) - 1)/(2K)`,
`ω - 1 ≤ K e^{2t} ω`, hence `∫_{-∞}^s (ω - 1) ≤ (ω(s) - 1)/2`.

* `volterra_exists`: `y, w` with `y' = w`, `w' = -2a w + q y`, `y → 1`, `w → 0` at `-∞`.
* `decaying_solution_exists`: `v = e^{as} y`, `v' = e^{as}(a y + w)` with `v'' = (a² + q) v`,
  `v v' → 0` and `e^{-as} v → 1` at `-∞`.
* `ne_zero_of_potential_nonneg`: if moreover `a² + q ≥ 0`, then `v` never vanishes
  (`(v v')' = v'² + (a² + q) v² ≥ 0` and `v v' → 0` give `v v' ≥ 0`, so `v²` is monotone).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory BoundedContinuousFunction
open scoped NNReal

namespace ArithCoh.Jorgenson.Gluing.CapModeExist

/-! ### The Bielecki weight -/

/-- The Bielecki weight `ω(t) = exp(K e^{2t})`. -/
def volWeight (K t : ℝ) : ℝ := Real.exp (K * Real.exp (2 * t))

theorem volWeight_pos (K t : ℝ) : 0 < volWeight K t := Real.exp_pos _

theorem one_le_volWeight {K : ℝ} (hK : 0 ≤ K) (t : ℝ) : 1 ≤ volWeight K t :=
  Real.one_le_exp (mul_nonneg hK (Real.exp_pos _).le)

theorem volWeight_continuous (K : ℝ) : Continuous (volWeight K) := by
  unfold volWeight; fun_prop

theorem volWeight_hasDerivAt (K t : ℝ) :
    HasDerivAt (volWeight K) (2 * K * Real.exp (2 * t) * volWeight K t) t := by
  have h := ((((hasDerivAt_id t).const_mul 2).exp).const_mul K).exp
  unfold volWeight
  convert h using 1
  simp only [id, mul_one]
  ring

theorem volWeight_mono {K : ℝ} (hK : 0 ≤ K) : Monotone (volWeight K) := fun s t h => by
  unfold volWeight
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK)

theorem tendsto_volWeight (K : ℝ) : Tendsto (volWeight K) atBot (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => 2 * t) atBot atBot := tendsto_id.const_mul_atBot (by norm_num)
  have h2 := (Real.tendsto_exp_atBot.comp h).const_mul K
  rw [mul_zero] at h2
  have h3 := (Real.continuous_exp.tendsto 0).comp h2
  rw [Real.exp_zero] at h3
  exact h3

theorem integrableOn_exp_volWeight {K : ℝ} (hK : 0 ≤ K) (r : ℝ) :
    IntegrableOn (fun t => Real.exp (2 * t) * volWeight K t) (Iic r) := by
  refine Integrable.mono' ((integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 2) r).mul_const
    (volWeight K r)) ?_ ?_
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (volWeight_continuous K) |>.aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (Real.exp_pos _) (volWeight_pos K t))]
    exact mul_le_mul_of_nonneg_left (volWeight_mono hK ht) (Real.exp_pos _).le

theorem integral_exp_volWeight {K : ℝ} (hK : 0 < K) (r : ℝ) :
    ∫ t in Iic r, Real.exp (2 * t) * volWeight K t = (volWeight K r - 1) / (2 * K) := by
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (f := fun t => volWeight K t / (2 * K))
    (m := 1 / (2 * K)) (a := r)
    (fun t _ => by
      have := (volWeight_hasDerivAt K t).div_const (2 * K)
      convert this using 1
      field_simp)
    (integrableOn_exp_volWeight hK.le r) ((tendsto_volWeight K).div_const _)
  rw [h]
  ring

theorem volWeight_sub_one_le (K t : ℝ) :
    volWeight K t - 1 ≤ K * (Real.exp (2 * t) * volWeight K t) := by
  set x := K * Real.exp (2 * t)
  have h := Real.add_one_le_exp (-x)
  have he : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos x).le
  unfold volWeight
  rw [← mul_assoc]
  nlinarith

theorem integrableOn_volWeight_sub_one {K : ℝ} (hK : 0 ≤ K) (r : ℝ) :
    IntegrableOn (fun t => volWeight K t - 1) (Iic r) := by
  refine Integrable.mono' ((integrableOn_exp_volWeight hK r).const_mul K) ?_ ?_
  · exact ((volWeight_continuous K).sub continuous_const).aestronglyMeasurable
  · refine Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [one_le_volWeight hK t])]
    exact volWeight_sub_one_le K t

theorem integral_volWeight_sub_one_le {K : ℝ} (hK : 0 < K) (r : ℝ) :
    ∫ t in Iic r, (volWeight K t - 1) ≤ (volWeight K r - 1) / 2 := by
  calc ∫ t in Iic r, (volWeight K t - 1)
      ≤ ∫ t in Iic r, K * (Real.exp (2 * t) * volWeight K t) :=
        setIntegral_mono_on (integrableOn_volWeight_sub_one hK.le r)
          ((integrableOn_exp_volWeight hK.le r).const_mul K) measurableSet_Iic
          (fun t _ => volWeight_sub_one_le K t)
    _ = (volWeight K r - 1) / 2 := by
        rw [integral_const_mul, integral_exp_volWeight hK]
        field_simp

/-- FTC for `r ↦ ∫_{-∞}^r f`. -/
theorem hasDerivAt_integral_Iic {f : ℝ → ℝ} (hf : Continuous f)
    (hi : ∀ r, IntegrableOn f (Iic r)) (r : ℝ) :
    HasDerivAt (fun r => ∫ t in Iic r, f t) (f r) r := by
  have e : (fun r' => ∫ t in Iic r', f t) = fun r' => (∫ t in Iic 0, f t) + ∫ t in (0 : ℝ)..r', f t := by
    funext r'
    rw [← intervalIntegral.integral_Iic_sub_Iic (hi 0) (hi r')]
    ring
  rw [e]
  exact ((hf.integral_hasStrictDerivAt 0 r).hasDerivAt).const_add _

/-! ### The Volterra operator -/

section Operator

variable (a : ℝ) (q : ℝ → ℝ) (K : ℝ)

/-- `G(t) = e^{2at} q(t) y(t)`, `y = ω z`. -/
def volG (z : ℝ →ᵇ ℝ) (t : ℝ) : ℝ := Real.exp (2 * a * t) * q t * (volWeight K t * z t)

/-- `F(r) = ∫_{-∞}^r G`. -/
def volF (z : ℝ →ᵇ ℝ) (r : ℝ) : ℝ := ∫ t in Iic r, volG a q K z t

/-- `W(r) = e^{-2ar} F(r)` (this is `y'`). -/
def volW (z : ℝ →ᵇ ℝ) (r : ℝ) : ℝ := Real.exp (-(2 * a * r)) * volF a q K z r

/-- `Y(s) = 1 + ∫_{-∞}^s W`. -/
def volY (z : ℝ →ᵇ ℝ) (s : ℝ) : ℝ := 1 + ∫ r in Iic s, volW a q K z r

variable {a q K} {C : ℝ}

theorem volG_continuous (hq : Continuous q) (z : ℝ →ᵇ ℝ) : Continuous (volG a q K z) := by
  unfold volG
  have := volWeight_continuous K
  have := z.continuous
  fun_prop

theorem volG_abs_le (hC : ∀ t, |q t| ≤ C * Real.exp (2 * t)) (hK : 0 ≤ K) (z : ℝ →ᵇ ℝ) (t : ℝ) :
    |volG a q K z t| ≤ Real.exp (2 * a * t) * (C * ‖z‖ * (Real.exp (2 * t) * volWeight K t)) := by
  unfold volG
  rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (volWeight_pos K t)]
  have hz : |z t| ≤ ‖z‖ := by simpa [Real.norm_eq_abs] using z.norm_coe_le_norm t
  have h1 := mul_le_mul (hC t) (mul_le_mul_of_nonneg_left hz (volWeight_pos K t).le)
    (mul_nonneg (volWeight_pos K t).le (abs_nonneg _)) (le_trans (abs_nonneg _) (hC t))
  have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (2 * a * t)).le
  calc _ = Real.exp (2 * a * t) * (|q t| * (volWeight K t * |z t|)) := by ring
    _ ≤ _ := h2
    _ = _ := by ring

theorem volG_integrableOn (hq : Continuous q) (hC : ∀ t, |q t| ≤ C * Real.exp (2 * t))
    (hC0 : 0 ≤ C) (ha : 0 ≤ a) (hK : 0 ≤ K) (z : ℝ →ᵇ ℝ) (r : ℝ) :
    IntegrableOn (volG a q K z) (Iic r) := by
  refine Integrable.mono' ((integrableOn_exp_mul_Iic (by linarith : (0 : ℝ) < 2 * a + 2) r).const_mul
    (C * ‖z‖ * volWeight K r)) (volG_continuous hq z).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
  rw [Real.norm_eq_abs]
  refine (volG_abs_le hC hK z t).trans ?_
  have he : Real.exp (2 * a * t) * Real.exp (2 * t) = Real.exp ((2 * a + 2) * t) := by
    rw [← Real.exp_add]; ring_nf
  have hw := volWeight_mono hK (show t ≤ r from ht)
  have hCz : 0 ≤ C * ‖z‖ := mul_nonneg hC0 (norm_nonneg _)
  calc Real.exp (2 * a * t) * (C * ‖z‖ * (Real.exp (2 * t) * volWeight K t))
      = C * ‖z‖ * volWeight K t * (Real.exp (2 * a * t) * Real.exp (2 * t)) := by ring
    _ ≤ C * ‖z‖ * volWeight K r * (Real.exp (2 * a * t) * Real.exp (2 * t)) := by
        gcongr
    _ = _ := by rw [he]

theorem volF_hasDerivAt (hq : Continuous q) (hC : ∀ t, |q t| ≤ C * Real.exp (2 * t))
    (hC0 : 0 ≤ C) (ha : 0 ≤ a) (hK : 0 ≤ K) (z : ℝ →ᵇ ℝ) (r : ℝ) :
    HasDerivAt (volF a q K z) (volG a q K z r) r :=
  hasDerivAt_integral_Iic (volG_continuous hq z) (volG_integrableOn hq hC hC0 ha hK z) r

theorem volW_hasDerivAt (hq : Continuous q) (hC : ∀ t, |q t| ≤ C * Real.exp (2 * t))
    (hC0 : 0 ≤ C) (ha : 0 ≤ a) (hK : 0 ≤ K) (z : ℝ →ᵇ ℝ) (r : ℝ) :
    HasDerivAt (volW a q K z) (-(2 * a) * volW a q K z r + q r * (volWeight K r * z r)) r := by
  have h1 : HasDerivAt (fun r => Real.exp (-(2 * a * r))) (Real.exp (-(2 * a * r)) * (-(2 * a))) r := by
    have := ((hasDerivAt_id r).const_mul (2 * a)).neg.exp
    simpa using this
  have h := h1.mul (volF_hasDerivAt hq hC hC0 ha hK z r)
  unfold volW
  convert h using 1
  have he : Real.exp (-(2 * a * r)) * Real.exp (2 * a * r) = 1 := by
    rw [← Real.exp_add]; simp
  unfold volG
  linear_combination (-(q r * (volWeight K r * z r))) * he

theorem volW_continuous (hq : Continuous q) (hC : ∀ t, |q t| ≤ C * Real.exp (2 * t))
    (hC0 : 0 ≤ C) (ha : 0 ≤ a) (hK : 0 ≤ K) (z : ℝ →ᵇ ℝ) : Continuous (volW a q K z) :=
  continuous_iff_continuousAt.2 fun r => (volW_hasDerivAt hq hC hC0 ha hK z r).continuousAt

theorem volW_abs_le (hq : Continuous q) (hC : ∀ t, |q t| ≤ C * Real.exp (2 * t))
    (hC0 : 0 ≤ C) (ha : 0 ≤ a) (hK : 0 < K) (z : ℝ →ᵇ ℝ) (r : ℝ) :
    |volW a q K z r| ≤ C * ‖z‖ * ((volWeight K r - 1) / (2 * K)) := by
  have e : volW a q K z r = ∫ t in Iic r, Real.exp (-(2 * a * r)) * volG a q K z t := by
    rw [volW, volF, integral_const_mul]
  rw [e, ← integral_exp_volWeight hK, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integrableOn_exp_volWeight hK.le r).const_mul _) ?_
  refine (ae_restrict_iff' measurableSet_Iic).mpr (Eventually.of_forall fun t ht => ?_)
  have ht' : t ≤ r := ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  have h1 := volG_abs_le (a := a) hC hK.le z t
  have he : Real.exp (-(2 * a * r)) * Real.exp (2 * a * t) ≤ 1 := by
    rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hB : 0 ≤ C * ‖z‖ * (Real.exp (2 * t) * volWeight K t) := by
    have := volWeight_pos K t; positivity
  calc Real.exp (-(2 * a * r)) * |volG a q K z t|
      ≤ Real.exp (-(2 * a * r)) *
          (Real.exp (2 * a * t) * (C * ‖z‖ * (Real.exp (2 * t) * volWeight K t))) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (Real.exp (-(2 * a * r)) * Real.exp (2 * a * t)) *
          (C * ‖z‖ * (Real.exp (2 * t) * volWeight K t)) := by ring
    _ ≤ 1 * (C * ‖z‖ * (Real.exp (2 * t) * volWeight K t)) := mul_le_mul_of_nonneg_right he hB
    _ = _ := by ring

theorem volW_integrableOn (hq : Continuous q) (hC : ∀ t, |q t| ≤ C * Real.exp (2 * t))
    (hC0 : 0 ≤ C) (ha : 0 ≤ a) (hK : 0 < K) (z : ℝ →ᵇ ℝ) (s : ℝ) :
    IntegrableOn (volW a q K z) (Iic s) := by
  refine Integrable.mono' ((integrableOn_volWeight_sub_one hK.le s).const_mul (C * ‖z‖ / (2 * K)))
    (volW_continuous hq hC hC0 ha hK.le z).aestronglyMeasurable (Eventually.of_forall fun r => ?_)
  rw [Real.norm_eq_abs]
  refine (volW_abs_le hq hC hC0 ha hK z r).trans (le_of_eq ?_)
  ring

theorem volY_hasDerivAt (hq : Continuous q) (hC : ∀ t, |q t| ≤ C * Real.exp (2 * t))
    (hC0 : 0 ≤ C) (ha : 0 ≤ a) (hK : 0 < K) (z : ℝ →ᵇ ℝ) (s : ℝ) :
    HasDerivAt (volY a q K z) (volW a q K z s) s :=
  (hasDerivAt_integral_Iic (volW_continuous hq hC hC0 ha hK.le z)
    (volW_integrableOn hq hC hC0 ha hK z) s).const_add 1

theorem volY_continuous (hq : Continuous q) (hC : ∀ t, |q t| ≤ C * Real.exp (2 * t))
    (hC0 : 0 ≤ C) (ha : 0 ≤ a) (hK : 0 < K) (z : ℝ →ᵇ ℝ) : Continuous (volY a q K z) :=
  continuous_iff_continuousAt.2 fun s => (volY_hasDerivAt hq hC hC0 ha hK z s).continuousAt

theorem volY_abs_sub_one_le (hq : Continuous q) (hC : ∀ t, |q t| ≤ C * Real.exp (2 * t))
    (hC0 : 0 ≤ C) (ha : 0 ≤ a) (hK : 0 < K) (z : ℝ →ᵇ ℝ) (s : ℝ) :
    |volY a q K z s - 1| ≤ C * ‖z‖ * ((volWeight K s - 1) / (4 * K)) := by
  have hCz : 0 ≤ C * ‖z‖ / (2 * K) := by positivity
  rw [volY, add_sub_cancel_left, ← Real.norm_eq_abs]
  calc ‖∫ r in Iic s, volW a q K z r‖
      ≤ ∫ r in Iic s, C * ‖z‖ / (2 * K) * (volWeight K r - 1) := by
        refine norm_integral_le_of_norm_le
          ((integrableOn_volWeight_sub_one hK.le s).const_mul _) (Eventually.of_forall fun r => ?_)
        rw [Real.norm_eq_abs]
        refine (volW_abs_le hq hC hC0 ha hK z r).trans (le_of_eq ?_)
        ring
    _ = C * ‖z‖ / (2 * K) * ∫ r in Iic s, (volWeight K r - 1) := integral_const_mul _ _
    _ ≤ C * ‖z‖ / (2 * K) * ((volWeight K s - 1) / 2) :=
        mul_le_mul_of_nonneg_left (integral_volWeight_sub_one_le hK s) hCz
    _ = _ := by field_simp; ring

theorem volG_sub (z₁ z₂ : ℝ →ᵇ ℝ) (t : ℝ) :
    volG a q K z₁ t - volG a q K z₂ t = volG a q K (z₁ - z₂) t := by
  simp only [volG, BoundedContinuousFunction.coe_sub, Pi.sub_apply]
  ring

theorem volY_sub (hq : Continuous q) (hC : ∀ t, |q t| ≤ C * Real.exp (2 * t))
    (hC0 : 0 ≤ C) (ha : 0 ≤ a) (hK : 0 < K) (z₁ z₂ : ℝ →ᵇ ℝ) (s : ℝ) :
    volY a q K z₁ s - volY a q K z₂ s = volY a q K (z₁ - z₂) s - 1 := by
  have hW : ∀ r, volW a q K z₁ r - volW a q K z₂ r = volW a q K (z₁ - z₂) r := fun r => by
    rw [volW, volW, volW, ← mul_sub, volF, volF, volF,
      ← integral_sub (volG_integrableOn hq hC hC0 ha hK.le z₁ r)
        (volG_integrableOn hq hC hC0 ha hK.le z₂ r)]
    simp_rw [volG_sub]
  rw [volY, volY, volY, add_sub_add_left_eq_sub, add_sub_cancel_left,
    ← integral_sub (volW_integrableOn hq hC hC0 ha hK z₁ s) (volW_integrableOn hq hC hC0 ha hK z₂ s)]
  simp_rw [hW]

/-- The Volterra map on `z = y/ω`. -/
def volMap (hq : Continuous q) (hC : ∀ t, |q t| ≤ C * Real.exp (2 * t))
    (hC0 : 0 ≤ C) (ha : 0 ≤ a) (hK : 0 < K) (z : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun s => volY a q K z s / volWeight K s)
    ((volY_continuous hq hC hC0 ha hK z).div (volWeight_continuous K)
      fun s => (volWeight_pos K s).ne')
    (1 + C * ‖z‖ / (4 * K)) fun s => by
      have h := volY_abs_sub_one_le hq hC hC0 ha hK z s
      have hw := one_le_volWeight hK.le s
      have hCz : 0 ≤ C * ‖z‖ / (4 * K) := by positivity
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (volWeight_pos K s),
        div_le_iff₀ (volWeight_pos K s)]
      have h1 : |volY a q K z s| ≤ 1 + |volY a q K z s - 1| := by
        have := abs_add_le (volY a q K z s - 1) 1
        simp only [sub_add_cancel, abs_one] at this
        linarith
      have h2 : C * ‖z‖ * ((volWeight K s - 1) / (4 * K)) = C * ‖z‖ / (4 * K) * (volWeight K s - 1) := by
        ring
      nlinarith

theorem volMap_apply (hq : Continuous q) (hC : ∀ t, |q t| ≤ C * Real.exp (2 * t))
    (hC0 : 0 ≤ C) (ha : 0 ≤ a) (hK : 0 < K) (z : ℝ →ᵇ ℝ) (s : ℝ) :
    volMap hq hC hC0 ha hK z s = volY a q K z s / volWeight K s := rfl

theorem volMap_contracting (hq : Continuous q) (hC : ∀ t, |q t| ≤ C * Real.exp (2 * t))
    (hC0 : 0 ≤ C) (ha : 0 ≤ a) (hK : 0 < K) (hCK : C ≤ K) :
    ContractingWith (1 / 4 : ℝ≥0) (volMap hq hC hC0 ha hK) := by
  refine ⟨by rw [div_lt_one (by norm_num)]; norm_num, LipschitzWith.of_dist_le_mul fun z₁ z₂ => ?_⟩
  have hd : (0 : ℝ) ≤ 1 / 4 * dist z₁ z₂ := by positivity
  simp only [NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  refine (BoundedContinuousFunction.dist_le hd).2 fun s => ?_
  rw [volMap_apply, volMap_apply, Real.dist_eq, ← sub_div, volY_sub hq hC hC0 ha hK, abs_div,
    abs_of_pos (volWeight_pos K s), div_le_iff₀ (volWeight_pos K s)]
  have h := volY_abs_sub_one_le hq hC hC0 ha hK (z₁ - z₂) s
  rw [← dist_eq_norm] at h
  have hw := one_le_volWeight hK.le s
  have hdd := dist_nonneg (x := z₁) (y := z₂)
  have hCK' : C / K ≤ 1 := (div_le_one hK).2 hCK
  have e : C * dist z₁ z₂ * ((volWeight K s - 1) / (4 * K)) =
      (C / K) * (dist z₁ z₂ * (volWeight K s - 1)) / 4 := by
    field_simp
  rw [e] at h
  have h3 : 0 ≤ dist z₁ z₂ * (volWeight K s - 1) := mul_nonneg hdd (by linarith)
  have h4 : (C / K) * (dist z₁ z₂ * (volWeight K s - 1)) ≤ dist z₁ z₂ * (volWeight K s - 1) := by
    nlinarith [div_nonneg hC0 hK.le]
  nlinarith

end Operator

/-! ### Existence -/

/-- **The Volterra solution.** For `a ≥ 0` and continuous `q` with `|q t| ≤ C e^{2t}`, there are
`y, w` with `y' = w`, `w' = -2a w + q y` on `ℝ`, `y → 1` and `w → 0` at `-∞`. -/
theorem volterra_exists {a C : ℝ} (ha : 0 ≤ a) {q : ℝ → ℝ} (hq : Continuous q) (hC0 : 0 ≤ C)
    (hC : ∀ t, |q t| ≤ C * Real.exp (2 * t)) :
    ∃ y w : ℝ → ℝ, (∀ s, HasDerivAt y (w s) s) ∧
      (∀ s, HasDerivAt w (-(2 * a) * w s + q s * y s) s) ∧
      Tendsto y atBot (𝓝 1) ∧ Tendsto w atBot (𝓝 0) := by
  have hK : (0 : ℝ) < C + 1 := by linarith
  set Φ := volMap (a := a) (K := C + 1) hq hC hC0 ha hK
  have hΦ := volMap_contracting hq hC hC0 ha hK (by linarith : C ≤ C + 1)
  set z := ContractingWith.fixedPoint Φ hΦ
  have hz : Φ z = z := ContractingWith.fixedPoint_isFixedPt hΦ
  have hyz : ∀ s, volY a q (C + 1) z s = volWeight (C + 1) s * z s := fun s => by
    have := congrArg (fun f : ℝ →ᵇ ℝ => f s) hz
    simp only [Φ, volMap_apply] at this
    rw [← this]
    field_simp [(volWeight_pos (C + 1) s).ne']
  refine ⟨volY a q (C + 1) z, volW a q (C + 1) z, volY_hasDerivAt hq hC hC0 ha hK z,
    fun s => ?_, ?_, ?_⟩
  · have h := volW_hasDerivAt hq hC hC0 ha hK.le z s
    rwa [← hyz] at h
  · have hlim : Tendsto (fun s => C * ‖z‖ * ((volWeight (C + 1) s - 1) / (4 * (C + 1)))) atBot
        (𝓝 0) := by
      have := (((tendsto_volWeight (C + 1)).sub_const 1).div_const (4 * (C + 1))).const_mul
        (C * ‖z‖)
      simpa using this
    have h0 : Tendsto (fun s => volY a q (C + 1) z s - 1) atBot (𝓝 0) :=
      squeeze_zero_norm (fun s => by
        rw [Real.norm_eq_abs]; exact volY_abs_sub_one_le hq hC hC0 ha hK z s) hlim
    simpa using h0.add_const 1
  · have hlim : Tendsto (fun s => C * ‖z‖ * ((volWeight (C + 1) s - 1) / (2 * (C + 1)))) atBot
        (𝓝 0) := by
      have := (((tendsto_volWeight (C + 1)).sub_const 1).div_const (2 * (C + 1))).const_mul
        (C * ‖z‖)
      simpa using this
    exact squeeze_zero_norm (fun s => by
      rw [Real.norm_eq_abs]; exact volW_abs_le hq hC hC0 ha hK z s) hlim

/-- **The decaying solution of `v'' = (a² + q) v` at `-∞`.** `v = e^{as} y`,
`v' = e^{as}(a y + w)`; `v v' → 0` and `e^{-as} v → 1` at `-∞`. -/
theorem decaying_solution_exists {a C : ℝ} (ha : 0 ≤ a) {q : ℝ → ℝ} (hq : Continuous q)
    (hC0 : 0 ≤ C) (hC : ∀ t, |q t| ≤ C * Real.exp (2 * t)) :
    ∃ v v' : ℝ → ℝ, (∀ s, HasDerivAt v (v' s) s) ∧
      (∀ s, HasDerivAt v' ((a ^ 2 + q s) * v s) s) ∧
      Tendsto (fun s => v s * v' s) atBot (𝓝 0) ∧
      Tendsto (fun s => Real.exp (-(a * s)) * v s) atBot (𝓝 1) := by
  obtain ⟨y, w, hy, hw, hy1, hw0⟩ := volterra_exists ha hq hC0 hC
  have hE : ∀ s, HasDerivAt (fun s => Real.exp (a * s)) (Real.exp (a * s) * a) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul a).exp
  refine ⟨fun s => Real.exp (a * s) * y s, fun s => Real.exp (a * s) * (a * y s + w s),
    fun s => ?_, fun s => ?_, ?_, ?_⟩
  · convert (hE s).mul (hy s) using 1; ring
  · convert (hE s).mul (((hy s).const_mul a).add (hw s)) using 1; simp only [Pi.add_apply]; ring
  · have hexp : ∀ s, Real.exp (a * s) * Real.exp (a * s) = Real.exp (2 * a * s) := fun s => by
      rw [← Real.exp_add]; ring_nf
    have e : (fun s => Real.exp (a * s) * y s * (Real.exp (a * s) * (a * y s + w s))) =
        fun s => a * Real.exp (2 * a * s) * y s ^ 2 + Real.exp (2 * a * s) * (y s * w s) := by
      funext s; rw [← hexp]; ring
    rw [e]
    have h1 : Tendsto (fun s => a * Real.exp (2 * a * s)) atBot (𝓝 0) := by
      rcases ha.eq_or_lt with h | h
      · simp [← h]
      · have : Tendsto (fun s : ℝ => 2 * a * s) atBot atBot :=
          tendsto_id.const_mul_atBot (by linarith)
        simpa using (Real.tendsto_exp_atBot.comp this).const_mul a
    have h2 : Tendsto (fun s => Real.exp (2 * a * s) * (y s * w s)) atBot (𝓝 0) := by
      have hyw : Tendsto (fun s => y s * w s) atBot (𝓝 0) := by simpa using hy1.mul hw0
      have hn : Tendsto (fun s => ‖y s * w s‖) atBot (𝓝 0) := by simpa using hyw.norm
      refine squeeze_zero_norm' ?_ hn
      filter_upwards [eventually_le_atBot 0] with s hs
      rw [norm_mul (Real.exp (2 * a * s)), Real.norm_eq_abs (Real.exp _), abs_of_pos (Real.exp_pos _)]
      have : Real.exp (2 * a * s) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      exact mul_le_of_le_one_left (norm_nonneg _) this
    simpa using (h1.mul (hy1.pow 2)).add h2
  · refine hy1.congr fun s => ?_
    rw [← mul_assoc, ← Real.exp_add]; simp

/-- **Positivity (maximum principle).** If `v'' = V v` with `V ≥ 0`, `v v' → 0` at `-∞` and
`e^{-as} v → 1` at `-∞`, then `v` never vanishes. -/
theorem ne_zero_of_potential_nonneg {a : ℝ} {V v v' : ℝ → ℝ} (hv : ∀ s, HasDerivAt v (v' s) s)
    (hv' : ∀ s, HasDerivAt v' (V s * v s) s) (hV : ∀ s, 0 ≤ V s)
    (htip : Tendsto (fun s => v s * v' s) atBot (𝓝 0))
    (hnorm : Tendsto (fun s => Real.exp (-(a * s)) * v s) atBot (𝓝 1)) (s : ℝ) : v s ≠ 0 := by
  have hP : ∀ s, HasDerivAt (fun s => v s * v' s) (v' s ^ 2 + V s * v s ^ 2) s := fun s => by
    convert (hv s).mul (hv' s) using 1; ring
  have hPmono : Monotone (fun s => v s * v' s) :=
    monotone_of_deriv_nonneg (fun s => (hP s).differentiableAt) fun s => by
      rw [(hP s).deriv]; nlinarith [hV s, sq_nonneg (v' s), sq_nonneg (v s)]
  have hPnn : ∀ s, 0 ≤ v s * v' s := by
    intro s
    by_contra hneg
    push_neg at hneg
    obtain ⟨t, ht1, ht2⟩ :=
      ((htip.eventually (lt_mem_nhds hneg)).and (eventually_le_atBot s)).exists
    exact absurd (hPmono ht2) (not_le.mpr ht1)
  have hQ : ∀ s, HasDerivAt (fun s => v s ^ 2) (2 * (v s * v' s)) s := fun s => by
    convert (hv s).pow 2 using 1; simp; ring
  have hQmono : Monotone (fun s => v s ^ 2) :=
    monotone_of_deriv_nonneg (fun s => (hQ s).differentiableAt) fun s => by
      rw [(hQ s).deriv]; linarith [hPnn s]
  obtain ⟨t, ht1, ht2⟩ :=
    ((hnorm.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (eventually_le_atBot s)).exists
  have hvt : v t ≠ 0 := by
    intro h0; rw [h0, mul_zero] at ht1; norm_num at ht1
  intro hs
  have := hQmono ht2
  simp only [hs] at this
  have : v t ^ 2 = 0 := le_antisymm (by simpa using this) (sq_nonneg _)
  exact hvt (pow_eq_zero_iff (by norm_num) |>.mp this)

end ArithCoh.Jorgenson.Gluing.CapModeExist
