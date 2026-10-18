module

public import RequestProject.Archimedean.ComplexFibreOriginalRealTraceFourierSpan
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import RequestProject.Archimedean.WentworthCircleRealSubspaceCore

set_option autoImplicit false

/-!
# Genuine REAL part projection on the complex Haar-L² boundary space

Real-valued circle data are a closed REAL-linear subspace of the
complex boundary Hilbert space. The original real trace map is only
real-linear, so complex-span density alone cannot establish the
needed real boundary trace-density assertion.

We construct the actual pointwise real projection on L² using
Mathlib's bounded linear Lp composition, then identify its action
on each signed Fourier basis vector using the original real and
imaginary mode components. In particular, for any complex coefficient
c, the projected Fourier term is a REAL-linear combination of the
two genuine real Fourier components.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open MeasureTheory

/-- Projection fixes every truly real-valued Fourier component. -/
theorem realPartH_modePart (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    realPartH (WentworthCollar.modePartH L n) =
      WentworthCollar.modePartH L n := by
  apply Lp.ext
  filter_upwards
    [(Complex.ofRealCLM.comp Complex.reCLM).coeFn_compLpL
      (p := 2) (μ := AddCircle.haarAddCircle) (WentworthCollar.modePartH L n),
     (WentworthCollar.modePartBoundaryMap L n).coeFn_toLp
      (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle]
    with θ hp hv
  simp only [realPartH, WentworthCollar.modePartH] at hp ⊢
  rw [hp, hv]
  simp [WentworthCollar.modePartBoundaryMap]

/-- Pure imaginary scalar multiples of genuine real-valued Fourier
components are annihilated by the pointwise real projection. -/
theorem realPartH_I_smul_modePart (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    realPartH (Complex.I • WentworthCollar.modePartH L n) = 0 := by
  apply Lp.ext
  filter_upwards
    [(Complex.ofRealCLM.comp Complex.reCLM).coeFn_compLpL
      (p := 2) (μ := AddCircle.haarAddCircle) (Complex.I • WentworthCollar.modePartH L n),
      Lp.coeFn_smul Complex.I (WentworthCollar.modePartH L n),
      (WentworthCollar.modePartBoundaryMap L n).coeFn_toLp
        (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle,
      Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle]
    with θ hp hs hv hz
  simp only [realPartH, WentworthCollar.modePartH] at hp hs ⊢
  rw [hp, hs, Pi.smul_apply, hv, hz]
  simp [WentworthCollar.modePartBoundaryMap, Complex.mul_re]

/-- The real projection of the actual complex Fourier basis vector
is exactly the REAL cosine-type Fourier component. -/
theorem realPartH_mode (n : ℤ) :
    realPartH (mode n) = WentworthCollar.modePartH Complex.reCLM n := by
  rw [← WentworthCollar.modePartH_re_add_im n, map_add,
    realPartH_modePart, realPartH_I_smul_modePart, add_zero]

/-- The real projection of I times a complex mode is minus its
genuine REAL sine-type Fourier component. -/
theorem realPartH_I_smul_mode (n : ℤ) :
    realPartH (Complex.I • mode n) =
      -WentworthCollar.modePartH Complex.imCLM n := by
  rw [← WentworthCollar.modePartH_re_add_im n, smul_add, smul_smul]
  have hII : Complex.I * Complex.I = -1 := by norm_num [Complex.I_mul_I]
  rw [hII, neg_smul, one_smul, map_add, map_neg,
    realPartH_I_smul_modePart, realPartH_modePart, zero_add]

/-- The projected Fourier term is a REAL linear combination of the
actual original real and imaginary Fourier component trace classes.
This precise c.re/c.im decomposition prevents a false complex-linearity
step in the real boundary trace-density proof. -/
theorem realPartH_smul_mode (c : ℂ) (n : ℤ) :
    realPartH (c • mode n) =
      c.re • WentworthCollar.modePartH Complex.reCLM n -
        c.im • WentworthCollar.modePartH Complex.imCLM n := by
  have hc : c = (c.re : ℂ) + (c.im : ℂ) * Complex.I := by
    simpa only [mul_comm] using (Complex.re_add_im c).symm
  conv_lhs => rw [hc, add_smul, mul_smul]
  change realPartH (c.re • mode n + c.im • (Complex.I • mode n)) = _
  rw [map_add, map_smul, map_smul,
    realPartH_mode, realPartH_I_smul_mode, smul_neg, sub_eq_add_neg]

end ArithCoh.Archimedean.WentworthCircle
end
