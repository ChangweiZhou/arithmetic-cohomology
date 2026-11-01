module

public import RequestProject.Theta.Analytic.PoissonMulti
public import RequestProject.Theta.Analytic.QuasiPeriodic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Theta inversion on the imaginary axis `Z = iY` (auxiliary for D01)

For `Y : Matrix ι ι ℝ` positive definite and `z ∈ ℂ^ι`:

* `integral_gaussChar`: `∫ exp(-π xᵀYx + 2πi x·w) dx = det(Y)^{-1/2} exp(-π wᵀY⁻¹w)`
  (`w` complex; `Y = BᵀB` and Mathlib's `integral_cexp_neg_mul_sum_add`);
* `riemannTheta_inversion_real`: by Poisson summation on `ℤ^ι` (`PoissonMulti.lean`),
  `θ(iY, z) = det(Y)^{-1/2} e^{-π zᵀY⁻¹z} θ(iY⁻¹, -iY⁻¹z)`;
* `gaussInt Z = ∫ exp(πi xᵀZx) dx`, with `gaussInt_imag : gaussInt (iY) = det(Y)^{-1/2}`.
-/

@[expose] public noncomputable section

open Complex Matrix MeasureTheory Set
open scoped Real

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complex quadratic form `Σ wⱼ Aⱼₖ wₖ` of a real matrix. -/
def cQuad (A : Matrix ι ι ℝ) (w : ι → ℂ) : ℂ := ∑ j, ∑ k, w j * ((A j k : ℝ) : ℂ) * w k

/-- The Gaussian character `exp(-π xᵀYx + 2πi x·w)`. -/
def gaussChar (Y : Matrix ι ι ℝ) (w : ι → ℂ) (x : ι → ℝ) : ℂ :=
  cexp (-(π : ℂ) * ((x ⬝ᵥ (Y *ᵥ x) : ℝ) : ℂ) + 2 * π * I * ∑ i, (x i : ℂ) * w i)

theorem continuous_gaussChar (Y : Matrix ι ι ℝ) (w : ι → ℂ) : Continuous (gaussChar Y w) := by
  unfold gaussChar
  refine Complex.continuous_exp.comp (Continuous.add ?_ ?_)
  · exact continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)))
  · exact continuous_const.mul (continuous_finset_sum _ fun i _ =>
      (Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const)

theorem norm_gaussChar (Y : Matrix ι ι ℝ) (w : ι → ℂ) (x : ι → ℝ) :
    ‖gaussChar Y w x‖ = Real.exp (-π * (x ⬝ᵥ (Y *ᵥ x)) - 2 * π * ∑ i, x i * (w i).im) := by
  rw [gaussChar, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im, Complex.re_sum, Finset.mul_sum]
  ring

theorem integrable_gaussChar {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (w : ι → ℂ) :
    Integrable (gaussChar Y w) := by
  obtain ⟨lam, hlam, hb⟩ := exists_uniform_of_pos Y fun x hx => by
    rw [realQuad_eq_dotProduct]
    exact hY.dotProduct_mulVec_pos hx
  set K := ∑ i, (2 * π / lam) * (w i).im ^ 2
  have hint := (integrable_exp_neg_quad hY (by positivity : (0 : ℝ) < π / 2)).const_mul
    (Real.exp K)
  refine hint.mono' (continuous_gaussChar Y w).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [norm_gaussChar, ← Real.exp_add, Real.exp_le_exp]
  have hq := hb x
  rw [realQuad_eq_dotProduct] at hq
  simp only [star_trivial] at hq
  have hterm : ∀ i, -(2 * π * (x i * (w i).im)) ≤
      π * lam / 2 * x i ^ 2 + 2 * π / lam * (w i).im ^ 2 := by
    intro i
    have key : π * lam / 2 * x i ^ 2 + 2 * π / lam * (w i).im ^ 2 + 2 * π * (x i * (w i).im) =
        π / (2 * lam) * (lam * x i + 2 * (w i).im) ^ 2 := by
      field_simp; ring
    have : 0 ≤ π / (2 * lam) * (lam * x i + 2 * (w i).im) ^ 2 := by positivity
    linarith
  have hlin : -(2 * π * ∑ i, x i * (w i).im) ≤ π * lam / 2 * ∑ i, x i ^ 2 + K := by
    calc -(2 * π * ∑ i, x i * (w i).im) = ∑ i, -(2 * π * (x i * (w i).im)) := by
          rw [Finset.mul_sum, Finset.sum_neg_distrib]
      _ ≤ ∑ i, (π * lam / 2 * x i ^ 2 + 2 * π / lam * (w i).im ^ 2) :=
          Finset.sum_le_sum fun i _ => hterm i
      _ = π * lam / 2 * ∑ i, x i ^ 2 + K := by rw [Finset.sum_add_distrib, Finset.mul_sum]
  nlinarith [Real.pi_pos]

theorem quad_mulVec_sum_sq (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    x ⬝ᵥ ((Bᵀ * B) *ᵥ x) = ∑ i, (B *ᵥ x) i ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  simp [dotProduct, sq]

/-- The linear term after the change of variables `v = Bx`. -/
theorem sum_lin_change {B : Matrix ι ι ℝ} (hB : IsUnit B.det) (w : ι → ℂ) (x : ι → ℝ) :
    ∑ i, (2 * π * I * ∑ j, ((B⁻¹ j i : ℝ) : ℂ) * w j) * (((B *ᵥ x) i : ℝ) : ℂ) =
      2 * π * I * ∑ i, (x i : ℂ) * w i := by
  have hinv : B⁻¹ * B = 1 := nonsing_inv_mul B hB
  have hj : ∀ j l, ∑ i, ((B⁻¹ j i : ℝ) : ℂ) * ((B i l : ℝ) : ℂ) = if j = l then 1 else 0 := by
    intro j l
    have := congrFun (congrFun hinv j) l
    rw [mul_apply, one_apply] at this
    have h2 : ((∑ i, B⁻¹ j i * B i l : ℝ) : ℂ) = ((if j = l then 1 else 0 : ℝ) : ℂ) := by
      rw [this]
    push_cast at h2
    rw [h2]
    split_ifs <;> simp
  simp only [mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul]
  simp_rw [mul_assoc (2 * (π : ℂ) * I)]
  rw [← Finset.mul_sum]
  congr 1
  calc ∑ i, (∑ j, ((B⁻¹ j i : ℝ) : ℂ) * w j) * ∑ l, ((B i l : ℝ) : ℂ) * (x l : ℂ)
      = ∑ j, ∑ l, w l * (x j : ℂ) * ∑ i, ((B⁻¹ l i : ℝ) : ℂ) * ((B i j : ℝ) : ℂ) := by
        simp only [Finset.sum_mul, Finset.mul_sum]
        conv_lhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        conv_lhs => rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i, (x i : ℂ) * w i := by
        simp_rw [hj, mul_ite, mul_one, mul_zero]
        simp [mul_comm]

theorem sum_sq_lin (B : Matrix ι ι ℝ) (w : ι → ℂ) :
    ∑ i, (∑ j, ((B⁻¹ j i : ℝ) : ℂ) * w j) ^ 2 = cQuad (B⁻¹ * (B⁻¹)ᵀ) w := by
  simp only [cQuad, mul_apply, transpose_apply, Complex.ofReal_sum, Complex.ofReal_mul, sq,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring

/-- **Gaussian Fourier transform** with a positive definite matrix and complex frequency. -/
theorem integral_gaussChar {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (w : ι → ℂ) :
    ∫ x, gaussChar Y w x = ((Real.sqrt Y.det)⁻¹ : ℝ) * cexp (-(π : ℂ) * cQuad Y⁻¹ w) := by
  obtain ⟨B, hB, rfl⟩ := Matrix.posDef_iff_eq_conjTranspose_mul_self.1 hY
  rw [conjTranspose_eq_transpose_of_trivial]
  have hBd : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det B).1 hB
  have hdet : (Matrix.toLin' B).det ≠ 0 := by
    rw [LinearMap.det_toLin']; exact hBd.ne_zero
  set c : ι → ℂ := fun i => 2 * π * I * ∑ j, ((B⁻¹ j i : ℝ) : ℂ) * w j
  set h : (ι → ℝ) → ℂ := fun v => cexp (-(π : ℂ) * ∑ i, (v i : ℂ) ^ 2 + ∑ i, c i * v i)
  have hfun : ∀ x, gaussChar (Bᵀ * B) w x = h (Matrix.toLin' B x) := fun x => by
    simp only [gaussChar, h, Matrix.toLin'_apply, quad_mulVec_sum_sq, c]
    rw [sum_lin_change hBd]
    push_cast
    rfl
  simp_rw [hfun]
  have hmap := MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
    (μ := (volume : Measure (ι → ℝ))) hdet
  have hL : Continuous (Matrix.toLin' B) := LinearMap.continuous_of_finiteDimensional _
  have hcont : Continuous h := by
    simp only [h]
    fun_prop
  rw [← integral_map (f := h) hL.aemeasurable hcont.aestronglyMeasurable, hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    GaussianFourier.integral_cexp_neg_mul_sum_add (by simp [Real.pi_pos]) c]
  have hc2 : (∑ i, c i ^ 2) / (4 * π) = -(π : ℂ) * cQuad (B⁻¹ * (B⁻¹)ᵀ) w := by
    simp only [c, mul_pow, ← Finset.mul_sum, sum_sq_lin]
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    rw [show (I : ℂ) ^ 2 = -1 from Complex.I_sq]
    ring
  have hinv : (Bᵀ * B)⁻¹ = B⁻¹ * (B⁻¹)ᵀ := by
    rw [Matrix.mul_inv_rev, transpose_nonsing_inv]
  rw [hc2, ← hinv, div_self (by exact_mod_cast Real.pi_ne_zero), Complex.one_cpow, one_mul,
    LinearMap.det_toLin', det_mul, det_transpose, Real.sqrt_mul_self_eq_abs, abs_inv,
    Complex.real_smul]

/-- The Gaussian integral `∫ exp(πi xᵀZx) dx`. -/
def gaussInt (Z : Matrix ι ι ℂ) : ℂ := ∫ x : ι → ℝ, cexp (π * I * thetaQuad Z (realVec x))

/-- `I • Y` for a real matrix `Y`. -/
abbrev imagMat (Y : Matrix ι ι ℝ) : Matrix ι ι ℂ := I • Y.map (↑)

theorem thetaQuad_imagMat (Y : Matrix ι ι ℝ) (x : ι → ℝ) :
    π * I * thetaQuad (imagMat Y) (realVec x) = -(π : ℂ) * ((x ⬝ᵥ (Y *ᵥ x) : ℝ) : ℂ) := by
  simp only [thetaQuad, realVec, dotProduct, mulVec, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show -(π : ℂ) = π * I * I by rw [mul_assoc, Complex.I_mul_I]; ring]
  ring

theorem gaussInt_imagMat {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    gaussInt (imagMat Y) = ((Real.sqrt Y.det)⁻¹ : ℝ) := by
  have := integral_gaussChar hY 0
  simp only [gaussChar, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at this
  rw [gaussInt]
  simp_rw [thetaQuad_imagMat]
  rw [this, cQuad]
  simp

theorem imagMat_isSiegel {Y : Matrix ι ι ℝ} (hY : Y.PosDef) : IsSiegel (imagMat Y) := by
  refine ⟨?_, ?_⟩
  · have hs : Yᵀ = Y := by
      have := hY.isHermitian
      rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
    ext i j
    simp only [transpose_apply, Matrix.smul_apply, Matrix.map_apply]
    rw [← transpose_apply Y j i, hs]
  · convert hY using 1
    ext i j
    simp

theorem inv_imagMat {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    (imagMat Y)⁻¹ = (-I) • (Y⁻¹).map (↑) := by
  have hu : IsUnit Y.det := hY.det_pos.ne'.isUnit
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    show (Y⁻¹).map ((↑) : ℝ → ℂ) * Y.map (↑) = (Y⁻¹ * Y).map Complex.ofRealHom from
      (Matrix.map_mul (f := Complex.ofRealHom)).symm, nonsing_inv_mul _ hu]
  ext i j
  simp [Matrix.one_apply, Complex.I_mul_I]

theorem intVec_eq_realVec (n : ι → ℤ) : intVec n = realVec (intRVec n) := by
  funext i; simp [intVec, realVec, intRVec]

theorem gaussChar_eq (Y : Matrix ι ι ℝ) (w : ι → ℂ) (x : ι → ℝ) :
    gaussChar Y w x = cexp (π * I * thetaQuad (imagMat Y) (realVec x) +
      2 * π * I * thetaPair (realVec x) w) := by
  rw [gaussChar, thetaQuad_imagMat]; rfl

theorem thetaTerm_imagMat (Y : Matrix ι ι ℝ) (z : ι → ℂ) (n : ι → ℤ) :
    thetaTerm (imagMat Y) z n = gaussChar Y z (intRVec n) := by
  rw [thetaTerm_eq, gaussChar_eq, intVec_eq_realVec]

theorem realVec_add' (a b : ι → ℝ) : realVec (a + b) = realVec a + realVec b := by
  funext i; simp [realVec]

theorem cQuad_eq (A : Matrix ι ι ℝ) (w : ι → ℂ) : cQuad A w = thetaQuad (A.map (↑)) w := rfl

theorem thetaQuad_imagMat_eq (Y : Matrix ι ι ℝ) (u : ι → ℂ) :
    thetaQuad (imagMat Y) u = I * thetaQuad (Y.map (↑)) u := by
  simp only [thetaQuad, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem isSymm_map_ofReal {Y : Matrix ι ι ℝ} (hY : Y.PosDef) :
    (Y.map ((↑) : ℝ → ℂ)).IsSymm := by
  have hs : Yᵀ = Y := by
    have := hY.isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  rw [Matrix.IsSymm, ← transpose_map, hs]

/-- The theta series of the Gaussian character, translated by `x`. -/
theorem gaussChar_translate {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (z : ι → ℂ) (n : ι → ℤ)
    (x : ι → ℝ) : gaussChar Y z (intRVec n + x) = gaussChar Y z x *
      thetaTerm (imagMat Y) (z + imagMat Y *ᵥ realVec x) n := by
  have hs := (imagMat_isSiegel hY).1
  rw [gaussChar_eq, gaussChar_eq, thetaTerm_eq, intVec_eq_realVec, realVec_add',
    thetaQuad_add hs, thetaPair_add_left, thetaPair_add_right, ← Complex.exp_add]
  congr 1
  ring

theorem continuous_realVec : Continuous (realVec : (ι → ℝ) → ι → ℂ) :=
  continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i)

theorem fourierTransform_gaussChar {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (z : ι → ℂ)
    (k : ι → ℤ) :
    ∫ x, gaussChar Y z x * fourierChar (-k) x =
      ((Real.sqrt Y.det)⁻¹ : ℝ) * cexp (-(π : ℂ) * cQuad Y⁻¹ z) *
        thetaTerm (imagMat Y⁻¹) (-I • ((Y⁻¹).map (↑) *ᵥ z)) k := by
  have hfun : ∀ x, gaussChar Y z x * fourierChar (-k) x = gaussChar Y (z - intVec k) x := by
    intro x
    rw [gaussChar, gaussChar, fourierChar, ← Complex.exp_add]
    congr 1
    simp only [Pi.sub_apply, Pi.neg_apply, Int.cast_neg, intVec, mul_sub, Finset.sum_sub_distrib]
    ring_nf
    simp only [Finset.sum_neg_distrib, mul_neg]
    rw [show ∑ i, (k i : ℂ) * (x i : ℂ) = ∑ i, (x i : ℂ) * (k i : ℂ) from
      Finset.sum_congr rfl fun i _ => mul_comm _ _]
    ring
  simp_rw [hfun]
  rw [integral_gaussChar hY, mul_assoc]
  congr 1
  rw [thetaTerm_eq, ← Complex.exp_add]
  congr 1
  have hs := isSymm_map_ofReal hY.inv
  rw [cQuad_eq, cQuad_eq, sub_eq_add_neg, thetaQuad_add hs, thetaQuad_neg,
    thetaQuad_imagMat_eq, thetaPair_eq_dotProduct, thetaPair_eq_dotProduct, mulVec_neg,
    dotProduct_neg, dotProduct_smul, smul_eq_mul]
  have hsym : z ⬝ᵥ ((Y⁻¹).map (↑) *ᵥ intVec k) = intVec k ⬝ᵥ ((Y⁻¹).map (↑) *ᵥ z) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs.eq, dotProduct_comm]
  rw [hsym]
  have hI : (I : ℂ) * I = -1 := Complex.I_mul_I
  linear_combination (2 * π * (intVec k ⬝ᵥ ((Y⁻¹).map (↑) *ᵥ z)) -
    π * thetaQuad ((Y⁻¹).map (↑)) (intVec k)) * hI

/-- **Theta inversion for `Z = iY`** (Poisson summation on `ℤ^ι`). -/
theorem riemannTheta_inversion_real {Y : Matrix ι ι ℝ} (hY : Y.PosDef) (z : ι → ℂ) :
    riemannTheta (imagMat Y) z = ((Real.sqrt Y.det)⁻¹ : ℝ) * cexp (-(π : ℂ) * cQuad Y⁻¹ z) *
      riemannTheta (imagMat Y⁻¹) (-I • ((Y⁻¹).map (↑) *ᵥ z)) := by
  have hSi := imagMat_isSiegel hY.inv
  have hP : Continuous fun x : ι → ℝ => ∑' n : ι → ℤ, gaussChar Y z (intRVec n + x) := by
    simp_rw [gaussChar_translate hY, tsum_mul_left]
    exact (continuous_gaussChar Y z).mul ((riemannTheta_continuous (imagMat_isSiegel hY).2).comp
      (continuous_const.add (continuous_const.matrix_mulVec continuous_realVec)))
  have hs : Summable fun k : ι → ℤ => ∫ x, gaussChar Y z x * fourierChar (-k) x := by
    simp_rw [fourierTransform_gaussChar hY]
    exact (summable_thetaTerm hSi.2 _).mul_left _
  have h := tsum_eq_tsum_fourierTransform (continuous_gaussChar Y z) (integrable_gaussChar hY z)
    hP hs
  simp_rw [fourierTransform_gaussChar hY, ← thetaTerm_imagMat] at h
  rw [riemannTheta, h, tsum_mul_left, riemannTheta]

end ArithCoh.Theta
