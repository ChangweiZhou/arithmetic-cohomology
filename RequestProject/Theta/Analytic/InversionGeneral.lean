module

public import RequestProject.Theta.Analytic.ThetaInversionReal
public import RequestProject.Theta.Analytic.ThetaFamilies
public import RequestProject.Theta.Analytic.Inversion
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# The theta inversion formula in `g` variables (roadmap row D01, analytic half)

**`thetaInversionFormula : ThetaInversionFormula ι`**, for every finite `ι`, with
`s Z = (gaussInt Z)⁻¹ = (∫ exp(πi xᵀZx) dx)⁻¹`.

Route:
1. `Z = iY` (`ThetaInversionReal.lean`): Poisson summation on `ℤ^ι` and the Gaussian Fourier
   transform give `gaussInt_sq_mul_det_imag` and `inversion_imag`.
2. For a general Siegel `Z₀ = X₀ + iY₀`, the complex line `W(t) = iY₀ + tX₀` stays in the Siegel
   space on a strip `|Im t| < ε` (`strip` lemmas), meets `Z₀` at `t = 1`, and is purely imaginary,
   `W(is) = i(Y₀ + sX₀)`, on the imaginary axis.
3. Both sides of both identities are holomorphic in `t` on the strip (θ along holomorphic families,
   `ThetaFamilies.lean`; `gaussInt ∘ W` by differentiation under the integral), and agree on
   the imaginary axis; the identity theorem gives them at `t = 1`.
-/

@[expose] public noncomputable section

open Complex Matrix MeasureTheory Filter Topology Set
open scoped Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The purely imaginary case in the target form -/

theorem det_neg_I_smul_imagMat (Y : Matrix ι ι ℝ) :
    ((-I) • imagMat Y).det = ((Y.det : ℝ) : ℂ) := by
  rw [imagMat, smul_smul, show -I * I = 1 by rw [neg_mul, Complex.I_mul_I, neg_neg], one_smul]
  exact (Complex.ofRealHom.map_det Y).symm

theorem gaussInt_sq_mul_det_imag {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    gaussInt (imagMat Y) ^ 2 * ((-I) • imagMat Y).det = 1 := by
  rw [gaussInt_imagMat hY, det_neg_I_smul_imagMat]
  have hd := hY.det_pos
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_pow, Real.sq_sqrt hd.le,
    inv_mul_cancel₀ hd.ne', Complex.ofReal_one]

theorem inversion_imag {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (z : ι → ℂ) :
    riemannTheta (-(imagMat Y)⁻¹) (-((imagMat Y)⁻¹ *ᵥ z)) * gaussInt (imagMat Y) =
      cexp (π * I * (z ⬝ᵥ ((imagMat Y)⁻¹ *ᵥ z))) * riemannTheta (imagMat Y) z := by
  rw [inv_imagMat hY, riemannTheta_inversion_real hY z, gaussInt_imagMat hY]
  have h1 : -((-I) • (Y⁻¹).map ((↑) : ℝ → ℂ)) = imagMat Y⁻¹ := by
    rw [neg_smul, neg_neg]
  have h2 : -(((-I) • (Y⁻¹).map ((↑) : ℝ → ℂ)) *ᵥ z) = -(-I • ((Y⁻¹).map (↑) *ᵥ z)) := by
    rw [neg_smul, Matrix.neg_mulVec, Matrix.smul_mulVec, neg_smul]
  rw [h1, h2, riemannTheta_neg]
  have h3 : π * I * (z ⬝ᵥ (((-I) • (Y⁻¹).map ((↑) : ℝ → ℂ)) *ᵥ z)) =
      (π : ℂ) * cQuad Y⁻¹ z := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, cQuad_eq, thetaQuad_eq_dotProduct]
    rw [show (π : ℂ) * I * (-I * (z ⬝ᵥ ((Y⁻¹).map (↑) *ᵥ z))) =
      π * (-(I * I)) * (z ⬝ᵥ ((Y⁻¹).map (↑) *ᵥ z)) by ring, Complex.I_mul_I, neg_neg, mul_one]
  rw [h3]
  have he : cexp (π * cQuad Y⁻¹ z) * cexp (-(π : ℂ) * cQuad Y⁻¹ z) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  linear_combination -(((Real.sqrt Y.det)⁻¹ : ℝ) : ℂ) *
    riemannTheta (imagMat Y⁻¹) (-I • ((Y⁻¹).map (↑) *ᵥ z)) * he

/-! ### The Gaussian integrand -/

theorem norm_cexp_thetaQuad (Z : Matrix ι ι ℂ) (x : ι → ℝ) :
    ‖cexp (π * I * thetaQuad Z (realVec x))‖ = Real.exp (-π * realQuad (Z.map Complex.im) x) := by
  rw [Complex.norm_exp]
  congr 1
  simp only [thetaQuad, realVec, realQuad, Complex.mul_re, Complex.mul_im, Complex.re_sum,
    Complex.im_sum, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Matrix.map_apply, Finset.mul_sum]
  simp

theorem continuous_cexp_thetaQuad (Z : Matrix ι ι ℂ) :
    Continuous fun x : ι → ℝ => cexp (π * I * thetaQuad Z (realVec x)) := by
  unfold thetaQuad realVec
  fun_prop

theorem integrable_exp_neg_sum_sq {c : ℝ} (hc : 0 < c) :
    Integrable fun x : ι → ℝ => Real.exp (-c * ∑ i, x i ^ 2) := by
  have := integrable_exp_neg_quad (Matrix.PosDef.one (n := ι) (R := ℝ)) hc
  refine this.congr (ae_of_all _ fun x => ?_)
  simp [dotProduct, sq]

theorem gaussInt_continuousAt {Z₀ : Matrix ι ι ℂ} (hZ₀ : IsSiegel Z₀) :
    ContinuousAt gaussInt Z₀ := by
  haveI : FirstCountableTopology (Matrix ι ι ℂ) :=
    inferInstanceAs (FirstCountableTopology (ι → ι → ℂ))
  obtain ⟨lam, hlam, δ, hδ, hnear⟩ := exists_realQuad_lower_near hZ₀.2
  have hev : ∀ᶠ Z in 𝓝 Z₀, ∀ i j, ‖Z i j - Z₀ i j‖ < δ := by
    refine eventually_all.2 fun i => eventually_all.2 fun j => ?_
    have hc : ContinuousAt (fun Z : Matrix ι ι ℂ => Z i j - Z₀ i j) Z₀ :=
      ((continuous_apply_apply i j).sub continuous_const).continuousAt
    simpa using hc.norm.eventually (gt_mem_nhds (by simpa using hδ))
  refine continuousAt_of_dominated (bound := fun x => Real.exp (-(π * lam) * ∑ i, x i ^ 2))
    (Eventually.of_forall fun Z => (continuous_cexp_thetaQuad Z).aestronglyMeasurable)
    (hev.mono fun Z hZ => ae_of_all _ fun x => ?_) (integrable_exp_neg_sum_sq (by positivity))
    (ae_of_all _ fun x => ?_)
  · rw [norm_cexp_thetaQuad, Real.exp_le_exp]
    have := hnear Z hZ x
    nlinarith [Real.pi_pos]
  · unfold thetaQuad
    exact (Complex.continuous_exp.comp (continuous_const.mul (continuous_finset_sum _
      fun i _ => continuous_finset_sum _ fun j _ =>
        (continuous_const.mul (continuous_apply_apply i j)).mul continuous_const))).continuousAt

/-! ### Identity theorem along the imaginary axis -/

theorem frequently_imag_axis {P : ℂ → Prop} {ε : ℝ} (hε : 0 < ε)
    (hP : ∀ s : ℝ, |s| < ε → P (I * s)) : ∃ᶠ t in 𝓝[≠] (0 : ℂ), P t := by
  set u : ℕ → ℂ := fun n => I * ((ε / (n + 2) : ℝ) : ℂ)
  have hu0 : Tendsto (fun n : ℕ => ε / ((n : ℝ) + 2)) atTop (𝓝 0) := by
    have := tendsto_const_div_atTop_nhds_zero_nat ε
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + 2)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact (tendsto_const_nhds.div_atTop h2)
  have hu : Tendsto u atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
    · have := (Complex.continuous_ofReal.tendsto 0).comp hu0
      simpa [u] using (tendsto_const_nhds (x := I)).mul this
    · simp only [u, mem_compl_iff, mem_singleton_iff, mul_eq_zero, Complex.I_ne_zero,
        Complex.ofReal_eq_zero, false_or]
      have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      exact (div_pos hε this).ne'
  refine hu.frequently (Eventually.frequently (Eventually.of_forall fun n => hP _ ?_))
  have : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  rw [abs_of_pos (div_pos hε this), div_lt_iff₀ this]
  nlinarith

/-! ### The complex line `t ↦ i Im Z₀ + t Re Z₀` -/

section Line

variable (Z₀ : Matrix ι ι ℂ)

/-- `W(t) = i·Im Z₀ + t·Re Z₀`. -/
def lineW (t : ℂ) : Matrix ι ι ℂ := Matrix.of fun i j => I * (Z₀ i j).im + t * (Z₀ i j).re

theorem lineW_apply (t : ℂ) (i j : ι) : lineW Z₀ t i j = I * (Z₀ i j).im + t * (Z₀ i j).re := rfl

theorem lineW_one : lineW Z₀ 1 = Z₀ := by
  ext i j
  rw [lineW_apply, one_mul, add_comm, mul_comm]
  exact Complex.re_add_im _

theorem lineW_imag (s : ℝ) :
    lineW Z₀ (I * s) = imagMat (Z₀.map Complex.im + s • Z₀.map Complex.re) := by
  ext i j
  simp only [lineW_apply, imagMat, Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply,
    smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]
  ring

theorem map_im_imagMat (Y : Matrix ι ι ℝ) : (imagMat Y).map Complex.im = Y := by
  ext i j; simp

theorem differentiable_lineW (i j : ι) : Differentiable ℂ fun t => lineW Z₀ t i j := by
  simp only [lineW_apply]
  fun_prop

theorem thetaQuad_lineW (t : ℂ) (x : ι → ℝ) :
    π * I * thetaQuad (lineW Z₀ t) (realVec x) =
      π * I * thetaQuad (lineW Z₀ 0) (realVec x) + t * (π * I * ((realQuad (Z₀.map Complex.re) x : ℝ) : ℂ)) := by
  simp only [thetaQuad, lineW_apply, realVec, realQuad, Matrix.map_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, zero_mul, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

variable {Z₀}

theorem exists_strip (hZ₀ : IsSiegel Z₀) : ∃ ε > 0, ∃ lam > 0, ∀ t : ℂ, |t.im| < ε →
    ∀ x : ι → ℝ, lam * ∑ i, x i ^ 2 ≤ realQuad ((lineW Z₀ t).map Complex.im) x := by
  obtain ⟨lam, hlam, δ, hδ, hnear⟩ := exists_realQuad_lower_near hZ₀.2
  set C : ℝ := ∑ i, ∑ j, |(Z₀ i j).re|
  have hC : ∀ i j, |(Z₀ i j).re| ≤ C := fun i j =>
    (Finset.single_le_sum (f := fun j => |(Z₀ i j).re|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |(Z₀ i j).re|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨δ / (C + 1), by positivity, lam, hlam, fun t ht x => ?_⟩
  set Z' : Matrix ι ι ℂ := Matrix.of fun i j => Z₀ i j + (I * t.im) * (Z₀ i j).re
  have hZ' : ∀ i j, ‖Z' i j - Z₀ i j‖ < δ := fun i j => by
    simp only [Z', Matrix.of_apply, add_sub_cancel_left, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    calc |t.im| * |(Z₀ i j).re| ≤ |t.im| * (C + 1) :=
          mul_le_mul_of_nonneg_left (by linarith [hC i j]) (abs_nonneg _)
      _ < δ / (C + 1) * (C + 1) := mul_lt_mul_of_pos_right ht (by positivity)
      _ = δ := by field_simp
  have heq : (lineW Z₀ t).map Complex.im = Z'.map Complex.im := by
    ext i j
    simp [lineW_apply, Z', Complex.mul_im]
  rw [heq]
  exact hnear Z' hZ' x

theorem lineW_isSiegel (hZ₀ : IsSiegel Z₀) {lam : ℝ} (hlam : 0 < lam) {t : ℂ}
    (hb : ∀ x : ι → ℝ, lam * ∑ i, x i ^ 2 ≤ realQuad ((lineW Z₀ t).map Complex.im) x) :
    IsSiegel (lineW Z₀ t) := by
  have hsym : (lineW Z₀ t).IsSymm := by
    refine Matrix.IsSymm.ext fun i j => ?_
    simp only [lineW_apply]
    rw [← transpose_apply Z₀ j i, hZ₀.1.eq]
  refine ⟨hsym, ?_⟩
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · change ((lineW Z₀ t).map Complex.im)ᴴ = _
    rw [conjTranspose_eq_transpose_of_trivial, ← transpose_map, hsym.eq]
  · have h := hb x
    rw [realQuad_eq_dotProduct] at h
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
      by_contra h'; push_neg at h'; exact hx (funext h')
    have hpos : 0 < ∑ k, x k ^ 2 := lt_of_lt_of_le (pow_pos (abs_pos.2 hi) 2 |>.trans_eq
      (sq_abs _)) (Finset.single_le_sum (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))
    nlinarith

theorem mul_exp_le (a s : ℝ) (ha : 0 < a) (hs : 0 ≤ s) :
    s * Real.exp (-a * s) ≤ 2 / a * Real.exp (-(a / 2) * s) := by
  have h1 : a * s / 2 + 1 ≤ Real.exp (a * s / 2) := Real.add_one_le_exp _
  have h2 : s ≤ 2 / a * Real.exp (a * s / 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]; nlinarith
  calc s * Real.exp (-a * s) ≤ 2 / a * Real.exp (a * s / 2) * Real.exp (-a * s) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = 2 / a * Real.exp (-(a / 2) * s) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

theorem abs_realQuad_le (X : Matrix ι ι ℝ) (x : ι → ℝ) :
    |realQuad X x| ≤ (∑ i, ∑ j, |X i j|) * ∑ k, x k ^ 2 := by
  unfold realQuad
  calc |∑ i, ∑ j, x i * X i j * x j| ≤ ∑ i, ∑ j, |x i * X i j * x j| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |X i j| * ∑ k, x k ^ 2 := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => by
          rw [abs_mul, abs_mul, mul_right_comm, mul_comm]
          exact mul_le_mul_of_nonneg_left (abs_mul_le_sum_sq x i j) (abs_nonneg _)
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [Finset.sum_mul]

/-- `t ↦ gaussInt (W t)` is holomorphic on the strip. -/
theorem differentiableAt_gaussInt_lineW {ε lam : ℝ} (hlam : 0 < lam)
    (hstrip : ∀ t : ℂ, |t.im| < ε →
      ∀ x : ι → ℝ, lam * ∑ i, x i ^ 2 ≤ realQuad ((lineW Z₀ t).map Complex.im) x)
    {t₀ : ℂ} (ht₀ : |t₀.im| < ε) : DifferentiableAt ℂ (fun t => gaussInt (lineW Z₀ t)) t₀ := by
  set D : Set ℂ := {t | |t.im| < ε}
  have hD : IsOpen D := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  set A : (ι → ℝ) → ℂ := fun x => π * I * thetaQuad (lineW Z₀ 0) (realVec x)
  set B : (ι → ℝ) → ℂ := fun x => π * I * ((realQuad (Z₀.map Complex.re) x : ℝ) : ℂ)
  set F : ℂ → (ι → ℝ) → ℂ := fun t x => cexp (A x + t * B x)
  have hF : ∀ t, gaussInt (lineW Z₀ t) = ∫ x, F t x := fun t => by
    rw [gaussInt]; congr 1; funext x; rw [thetaQuad_lineW]
  simp_rw [hF]
  set Cx : ℝ := ∑ i, ∑ j, |(Z₀.map Complex.re) i j|
  have hnormF : ∀ t x, ‖F t x‖ = Real.exp (-π * realQuad ((lineW Z₀ t).map Complex.im) x) :=
    fun t x => by rw [← norm_cexp_thetaQuad, thetaQuad_lineW]
  have hcontF : ∀ t, Continuous (F t) := fun t => by
    have : F t = fun x => cexp (π * I * thetaQuad (lineW Z₀ t) (realVec x)) := by
      funext x; simp only [F, A, B]; rw [thetaQuad_lineW Z₀ t x]
    rw [this]; exact continuous_cexp_thetaQuad _
  have hcontB : Continuous B := by
    simp only [B, realQuad]; fun_prop
  have hbound : ∀ t ∈ D, ∀ x, ‖B x * F t x‖ ≤
      π * Cx * (2 / (π * lam) * Real.exp (-(π * lam / 2) * ∑ i, x i ^ 2)) := fun t ht x => by
    rw [norm_mul, hnormF]
    have hB : ‖B x‖ ≤ π * Cx * ∑ i, x i ^ 2 := by
      simp only [B, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (abs_realQuad_le _ x) Real.pi_pos.le
    have hS : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have he : Real.exp (-π * realQuad ((lineW Z₀ t).map Complex.im) x) ≤
        Real.exp (-(π * lam) * ∑ i, x i ^ 2) := by
      rw [Real.exp_le_exp]; have := hstrip t ht x; nlinarith [Real.pi_pos]
    have hCx : 0 ≤ Cx := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc ‖B x‖ * Real.exp (-π * realQuad ((lineW Z₀ t).map Complex.im) x)
        ≤ π * Cx * ((∑ i, x i ^ 2) * Real.exp (-(π * lam) * ∑ i, x i ^ 2)) := by
          rw [← mul_assoc]
          exact mul_le_mul hB he (Real.exp_pos _).le (by positivity)
      _ ≤ π * Cx * (2 / (π * lam) * Real.exp (-(π * lam / 2) * ∑ i, x i ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_exp_le (π * lam) _ (by positivity) hS) (by positivity)
  have hint0 : Integrable (F t₀) := by
    refine (integrable_exp_neg_sum_sq (c := π * lam) (by positivity)).mono'
      (hcontF t₀).aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [hnormF, Real.exp_le_exp]; have := hstrip t₀ ht₀ x; nlinarith [Real.pi_pos]
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := F)
    (F' := fun t x => B x * F t x) (x₀ := t₀) (hD.mem_nhds ht₀)
    (Eventually.of_forall fun t => (hcontF t).aestronglyMeasurable) hint0
    (hcontB.mul (hcontF t₀)).aestronglyMeasurable
    (ae_of_all _ fun x t ht => hbound t ht x)
    (((integrable_exp_neg_sum_sq (c := π * lam / 2) (by positivity)).const_mul _).const_mul _)
    (ae_of_all _ fun x t _ => by
      have h := ((hasDerivAt_id t).mul_const (B x)).const_add (A x) |>.cexp
      simp only [F]
      convert h using 1
      simp only [id, one_mul]
      ring)
  exact this.2.differentiableAt

end Line

/-! ### Analytic continuation off the imaginary axis -/

/-- Identity theorem on the strip `|Im t| < ε`, from agreement on the imaginary axis. -/
theorem eq_one_of_strip {ε : ℝ} (hε : 0 < ε) {f g : ℂ → ℂ}
    (hf : ∀ t : ℂ, |t.im| < ε → DifferentiableAt ℂ f t)
    (hg : ∀ t : ℂ, |t.im| < ε → DifferentiableAt ℂ g t)
    (hfg : ∀ s : ℝ, |s| < ε → f (I * s) = g (I * s)) : f 1 = g 1 := by
  set D : Set ℂ := {t | |t.im| < ε}
  have hD : IsOpen D := isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hconv : Convex ℝ D := by
    have : D = Complex.imLm ⁻¹' Ioo (-ε) ε := by
      ext t; simp [D, abs_lt]
    rw [this]
    exact (convex_Ioo _ _).linear_preimage _
  have h0 : (0 : ℂ) ∈ D := by simp [D, hε]
  have h1 : (1 : ℂ) ∈ D := by simp [D, hε]
  have hfa : AnalyticOnNhd ℂ f D :=
    DifferentiableOn.analyticOnNhd (fun t ht => (hf t ht).differentiableWithinAt) hD
  have hga : AnalyticOnNhd ℂ g D :=
    DifferentiableOn.analyticOnNhd (fun t ht => (hg t ht).differentiableWithinAt) hD
  exact hfa.eqOn_of_preconnected_of_frequently_eq hga hconv.isPreconnected h0
    (frequently_imag_axis hε hfg) h1

theorem lineW_imag_posDef {Z₀ : Matrix ι ι ℂ} (hZ₀ : IsSiegel Z₀) {lam : ℝ} (hlam : 0 < lam)
    {s : ℝ} (hb : ∀ x : ι → ℝ, lam * ∑ i, x i ^ 2 ≤
      realQuad ((lineW Z₀ (I * s)).map Complex.im) x) :
    (Z₀.map Complex.im + s • Z₀.map Complex.re).PosDef := by
  have := (lineW_isSiegel hZ₀ hlam hb).2
  rwa [lineW_imag, map_im_imagMat] at this

theorem abs_im_I_mul (s : ℝ) : |(I * (s : ℂ)).im| = |s| := by simp

/-- **`gaussInt(Z)² · det(-iZ) = 1`** on the Siegel space. -/
theorem gaussInt_sq_mul_det {Z : Matrix ι ι ℂ} (hZ : IsSiegel Z) :
    gaussInt Z ^ 2 * ((-I) • Z).det = 1 := by
  obtain ⟨ε, hε, lam, hlam, hstrip⟩ := exists_strip hZ
  have hdet : ∀ i j, Differentiable ℂ fun t => ((-I) • lineW Z t) i j := fun i j =>
    (differentiable_const _).mul (differentiable_lineW Z i j)
  have key := eq_one_of_strip hε (f := fun t => gaussInt (lineW Z t) ^ 2 * ((-I) • lineW Z t).det)
    (g := fun _ => 1)
    (fun t ht => ((differentiableAt_gaussInt_lineW hlam hstrip ht).pow 2).mul
      ((differentiableOn_det_family (U := univ) fun i j => (hdet i j).differentiableOn)
        |>.differentiableAt univ_mem))
    (fun _ _ => differentiableAt_const _)
    (fun s hs => by
      have hY := lineW_imag_posDef hZ hlam (hstrip _ (by rw [abs_im_I_mul]; exact hs))
      beta_reduce
      rw [lineW_imag]
      exact gaussInt_sq_mul_det_imag hY)
  beta_reduce at key
  rw [lineW_one] at key
  exact key

theorem gaussInt_ne_zero {Z : Matrix ι ι ℂ} (hZ : IsSiegel Z) : gaussInt Z ≠ 0 := by
  intro h
  have := gaussInt_sq_mul_det hZ
  rw [h] at this
  simp at this

/-- **Theta inversion**, with `gaussInt Z = det(-iZ)^{-1/2}`. -/
theorem inversion_gaussInt {Z : Matrix ι ι ℂ} (hZ : IsSiegel Z) (z : ι → ℂ) :
    riemannTheta (-Z⁻¹) (-(Z⁻¹ *ᵥ z)) * gaussInt Z =
      cexp (π * I * (z ⬝ᵥ (Z⁻¹ *ᵥ z))) * riemannTheta Z z := by
  obtain ⟨ε, hε, lam, hlam, hstrip⟩ := exists_strip hZ
  have hW : ∀ i j, DifferentiableOn ℂ (fun t => lineW Z t i j) {t : ℂ | |t.im| < ε} :=
    fun i j => (differentiable_lineW Z i j).differentiableOn
  have hD : IsOpen {t : ℂ | |t.im| < ε} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hSieg : ∀ t : ℂ, |t.im| < ε → IsSiegel (lineW Z t) := fun t ht =>
    lineW_isSiegel hZ hlam (hstrip t ht)
  have hinv : ∀ i j, DifferentiableOn ℂ (fun t => (lineW Z t)⁻¹ i j) {t : ℂ | |t.im| < ε} :=
    differentiableOn_inv_family hW fun t ht => (hSieg t ht).det_ne_zero
  have hv : ∀ i, DifferentiableOn ℂ (fun t => (-((lineW Z t)⁻¹ *ᵥ z)) i)
      {t : ℂ | |t.im| < ε} := fun i => by
    simp only [Pi.neg_apply, mulVec, dotProduct]
    exact (DifferentiableOn.fun_sum fun j _ => (hinv i j).mul (differentiableOn_const _)).neg
  have hM : ∀ i j, DifferentiableOn ℂ (fun t => (-(lineW Z t)⁻¹) i j) {t : ℂ | |t.im| < ε} :=
    fun i j => (hinv i j).neg
  have hq : DifferentiableOn ℂ (fun t => z ⬝ᵥ ((lineW Z t)⁻¹ *ᵥ z)) {t : ℂ | |t.im| < ε} := by
    simp only [mulVec, dotProduct]
    exact DifferentiableOn.fun_sum fun i _ => (differentiableOn_const _).mul
      (DifferentiableOn.fun_sum fun j _ => (hinv i j).mul (differentiableOn_const _))
  have hθ1 : ∀ t : ℂ, |t.im| < ε → DifferentiableAt ℂ
      (fun t => riemannTheta (-(lineW Z t)⁻¹) (-((lineW Z t)⁻¹ *ᵥ z))) t := fun t ht =>
    differentiableAt_riemannTheta_family (M := fun t => -(lineW Z t)⁻¹)
      (v := fun t => -((lineW Z t)⁻¹ *ᵥ z)) hD hM hv ht (hSieg t ht).neg_inv.2
  have hθ2 : ∀ t : ℂ, |t.im| < ε → DifferentiableAt ℂ
      (fun t => riemannTheta (lineW Z t) z) t := fun t ht =>
    differentiableAt_riemannTheta_family (M := fun t => lineW Z t) (v := fun _ => z) hD hW
      (fun _ => differentiableOn_const _) ht (hSieg t ht).2
  have hG : ∀ t : ℂ, |t.im| < ε → DifferentiableAt ℂ (fun t => gaussInt (lineW Z t)) t :=
    fun t ht => differentiableAt_gaussInt_lineW hlam hstrip ht
  have hE : ∀ t : ℂ, |t.im| < ε → DifferentiableAt ℂ
      (fun t => cexp (π * I * (z ⬝ᵥ ((lineW Z t)⁻¹ *ᵥ z)))) t := fun t ht =>
    ((differentiableOn_const _).mul hq).cexp.differentiableAt (hD.mem_nhds ht)
  have key := eq_one_of_strip hε
    (f := fun t => riemannTheta (-(lineW Z t)⁻¹) (-((lineW Z t)⁻¹ *ᵥ z)) * gaussInt (lineW Z t))
    (g := fun t => cexp (π * I * (z ⬝ᵥ ((lineW Z t)⁻¹ *ᵥ z))) * riemannTheta (lineW Z t) z)
    (fun t ht => (hθ1 t ht).mul (hG t ht))
    (fun t ht => (hE t ht).mul (hθ2 t ht))
    (fun s hs => by
      have hY := lineW_imag_posDef hZ hlam (hstrip _ (by rw [abs_im_I_mul]; exact hs))
      beta_reduce
      rw [lineW_imag]
      exact inversion_imag hY z)
  beta_reduce at key
  rw [lineW_one] at key
  exact key

/-- `gaussInt` is continuous on the Siegel space. -/
theorem continuousOn_gaussInt : ContinuousOn gaussInt {Z : Matrix ι ι ℂ | IsSiegel Z} :=
  fun _ hZ => (gaussInt_continuousAt hZ).continuousWithinAt

/-- **D01: the theta inversion formula in `card ι` variables**, with `s Z = (∫ e^{πi xᵀZx} dx)⁻¹`. -/
theorem thetaInversionFormula : ThetaInversionFormula ι := by
  refine ⟨fun Z => (gaussInt Z)⁻¹, fun Z hZ => ?_, ?_, fun Z hZ hre => ?_, fun Z hZ z => ?_⟩
  · have h := gaussInt_sq_mul_det hZ
    have hne := gaussInt_ne_zero hZ
    rw [inv_pow]
    field_simp
    linear_combination -h
  · exact continuousOn_gaussInt.inv₀ fun Z hZ => gaussInt_ne_zero hZ
  · have hZY : Z = imagMat (Z.map Complex.im) := by
      ext i j
      simp only [imagMat, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
      conv_lhs => rw [← Complex.re_add_im (Z i j), hre i j]
      simp [mul_comm]
    have hY : (Z.map Complex.im).PosDef := hZ.2
    beta_reduce
    rw [hZY, gaussInt_imagMat hY, ← Complex.ofReal_inv, inv_inv, Complex.ofReal_re]
    exact Real.sqrt_pos.2 hY.det_pos
  · have h := inversion_gaussInt hZ z
    have hne := gaussInt_ne_zero hZ
    field_simp
    linear_combination h

end ArithCoh.Theta
