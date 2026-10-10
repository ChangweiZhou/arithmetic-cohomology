module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.Tactic

/-! Fresh reconstruction of the Schur estimate from actual row/column
masses. Weighted Cauchy–Schwarz gives each row estimate, and absolute Fubini
controls its integral. No bounded-operator or L2-output premise is assumed. -/

@[expose] public noncomputable section

open MeasureTheory Filter

namespace ArithCoh.Archimedean

private theorem schur_real_inner_toLp
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {a b : Y → ℝ} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    inner ℝ (ha.toLp a) (hb.toLp b) = ∫ y, a y * b y ∂ν := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with y hya hyb
  simp only [hya, hyb, RCLike.inner_apply, conj_trivial, mul_comm]

private theorem schur_real_integral_mul_sq_le
    {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    {a b : Y → ℝ} (ha : MemLp a 2 ν) (hb : MemLp b 2 ν) :
    (∫ y, a y * b y ∂ν) ^ 2 ≤ (∫ y, a y ^ 2 ∂ν) * ∫ y, b y ^ 2 ∂ν := by
  have h := real_inner_mul_inner_self_le (ha.toLp a) (hb.toLp b)
  rw [schur_real_inner_toLp ha hb, schur_real_inner_toLp ha ha,
    schur_real_inner_toLp hb hb] at h
  simpa only [pow_two] using h

private theorem schur_weighted_cauchy_schwarz
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    (w : Y → ℝ) (f : Y → ℂ)
    (hw : Measurable w) (hf : Measurable f) (hw0 : ∀ y, 0 ≤ w y)
    (hwi : Integrable w ν) (hwfi : Integrable (fun y => w y * ‖f y‖ ^ 2) ν) :
    Integrable (fun y => w y * ‖f y‖) ν ∧
      (∫ y, w y * ‖f y‖ ∂ν) ^ 2 ≤ (∫ y, w y ∂ν) * ∫ y, w y * ‖f y‖ ^ 2 ∂ν := by
  let a := fun y => Real.sqrt (w y)
  let b := fun y => Real.sqrt (w y) * ‖f y‖
  have haa : (fun y => a y ^ 2) = w := funext (fun y => Real.sq_sqrt (hw0 y))
  have hbb : (fun y => b y ^ 2) = (fun y => w y * ‖f y‖ ^ 2) := by
    funext y
    dsimp only [b]
    rw [mul_pow, Real.sq_sqrt (hw0 y)]
  have hab : (fun y => a y * b y) = (fun y => w y * ‖f y‖) := by
    funext y
    dsimp only [a, b]
    rw [← mul_assoc, Real.mul_self_sqrt (hw0 y)]
  have ha : MemLp a 2 ν := by
    apply (memLp_two_iff_integrable_sq hw.sqrt.aestronglyMeasurable).mpr
    rw [haa]
    exact hwi
  have hb : MemLp b 2 ν := by
    apply (memLp_two_iff_integrable_sq (hw.sqrt.mul hf.norm).aestronglyMeasurable).mpr
    rw [hbb]
    exact hwfi
  have hi := ha.integrable_mul hb
  change Integrable (fun y => a y * b y) ν at hi
  rw [hab] at hi
  have hcs := schur_real_integral_mul_sq_le ha hb
  rw [hab, haa, hbb] at hcs
  exact ⟨hi, hcs⟩

/-- The actual Schur estimate, including a.e. existence of its literal
integral, L2 membership, and the squared integral bound. -/
theorem heatKernel_schur_memLp_and_energy
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (K : X → Y → ℂ) (f : Y → ℂ)
    (hK : Measurable (Function.uncurry K)) (hf : Measurable f) (hfm : MemLp f 2 ν)
    {R C : ℝ} (hR : 0 ≤ R) (hC : 0 ≤ C)
    (hrow : ∀ x, Integrable (fun y => ‖K x y‖) ν)
    (hcol : ∀ y, Integrable (fun x => ‖K x y‖) μ)
    (hrow_bound : ∀ x, (∫ y, ‖K x y‖ ∂ν) ≤ R)
    (hcol_bound : ∀ y, (∫ x, ‖K x y‖ ∂μ) ≤ C) :
    (∀ᵐ x ∂μ, Integrable (fun y => K x y * f y) ν) ∧
      MemLp (fun x => ∫ y, K x y * f y ∂ν) 2 μ ∧
      (∫ x, ‖∫ y, K x y * f y ∂ν‖ ^ 2 ∂μ) ≤
        R * C * ∫ y, ‖f y‖ ^ 2 ∂ν := by
  let W : X × Y → ℝ := fun p => ‖K p.1 p.2‖ * ‖f p.2‖ ^ 2
  have hWm : Measurable W := hK.norm.mul ((hf.comp measurable_snd).norm.pow_const 2)
  have hW0 (p : X × Y) : 0 ≤ W p := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  have hf2 : Integrable (fun y => ‖f y‖ ^ 2) ν :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hfm
  have hWiCol (y : Y) : Integrable (fun x => W (x, y)) μ :=
    (hcol y).mul_const (‖f y‖ ^ 2)
  have hWnormCol (y : Y) : (∫ x, ‖W (x, y)‖ ∂μ) =
      (∫ x, ‖K x y‖ ∂μ) * ‖f y‖ ^ 2 := by
    simp only [W, norm_mul, norm_norm, norm_pow]
    exact integral_mul_const _ _
  have hWnormi : Integrable (fun y => ∫ x, ‖W (x, y)‖ ∂μ) ν := by
    apply (hf2.const_mul C).mono'
      (hWm.norm.stronglyMeasurable.integral_prod_left' (μ := μ)).aestronglyMeasurable
    exact Eventually.of_forall (fun y => by
      rw [Real.norm_of_nonneg (integral_nonneg (fun x => norm_nonneg _)), hWnormCol y]
      exact mul_le_mul_of_nonneg_right (hcol_bound y) (sq_nonneg _))
  have hWi : Integrable W (μ.prod ν) :=
    (integrable_prod_iff' hWm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall hWiCol, hWnormi⟩
  have hWtotal : (∫ x, ∫ y, W (x, y) ∂ν ∂μ) ≤ C * ∫ y, ‖f y‖ ^ 2 ∂ν := by
    rw [integral_integral_swap hWi]
    calc
      _ ≤ ∫ y, C * ‖f y‖ ^ 2 ∂ν := by
        apply integral_mono_ae hWi.integral_prod_right (hf2.const_mul C)
        exact Eventually.of_forall (fun y => by
          change (∫ x, ‖K x y‖ * ‖f y‖ ^ 2 ∂μ) ≤ _
          rw [integral_mul_const]
          exact mul_le_mul_of_nonneg_right (hcol_bound y) (sq_nonneg _))
      _ = _ := integral_const_mul _ _
  let g := fun x => ∫ y, K x y * f y ∂ν
  have hgm : Measurable g :=
    ((hK.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  have hpoint : ∀ᵐ x ∂μ, Integrable (fun y => K x y * f y) ν ∧
      ‖g x‖ ^ 2 ≤ R * ∫ y, W (x, y) ∂ν := by
    filter_upwards [hWi.prod_right_ae] with x hx
    have hmx : Measurable (fun y => K x y) :=
      hK.comp (measurable_const.prodMk measurable_id)
    have hw := schur_weighted_cauchy_schwarz ν (fun y => ‖K x y‖) f
      hmx.norm hf (fun y => norm_nonneg _) (hrow x) hx
    have hi : Integrable (fun y => K x y * f y) ν :=
      hw.1.mono' (hmx.mul hf).aestronglyMeasurable
        (Eventually.of_forall (fun y => by rw [norm_mul]))
    refine ⟨hi, ?_⟩
    have hn : ‖g x‖ ≤ ∫ y, ‖K x y‖ * ‖f y‖ ∂ν := by
      simpa only [g, norm_mul] using norm_integral_le_integral_norm (fun y => K x y * f y)
    have hz : 0 ≤ ∫ y, ‖K x y‖ * ‖f y‖ ∂ν :=
      integral_nonneg (fun y => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc
      _ ≤ (∫ y, ‖K x y‖ * ‖f y‖ ∂ν) ^ 2 := by nlinarith [norm_nonneg (g x)]
      _ ≤ (∫ y, ‖K x y‖ ∂ν) * ∫ y, ‖K x y‖ * ‖f y‖ ^ 2 ∂ν := hw.2
      _ ≤ R * ∫ y, W (x, y) ∂ν :=
        mul_le_mul_of_nonneg_right (hrow_bound x) (integral_nonneg (fun y => hW0 (x, y)))
  have hgsq : Integrable (fun x => ‖g x‖ ^ 2) μ := by
    apply (hWi.integral_prod_left.const_mul R).mono' (hgm.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [hpoint] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx.2
  refine ⟨hpoint.mono (fun x hx => hx.1),
    (memLp_two_iff_integrable_sq_norm hgm.aestronglyMeasurable).mpr hgsq, ?_⟩
  calc
    _ ≤ ∫ x, R * ∫ y, W (x, y) ∂ν ∂μ :=
      integral_mono_ae hgsq (hWi.integral_prod_left.const_mul R) (hpoint.mono (fun x hx => hx.2))
    _ = R * ∫ x, ∫ y, W (x, y) ∂ν ∂μ := integral_const_mul _ _
    _ ≤ R * (C * ∫ y, ‖f y‖ ^ 2 ∂ν) := mul_le_mul_of_nonneg_left hWtotal hR
    _ = _ := by ring

end ArithCoh.Archimedean
