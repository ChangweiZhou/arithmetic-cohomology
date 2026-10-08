module

public import RequestProject.Archimedean.ChartForms
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The actual chart Dolbeault kernel and the Cauchy--Riemann equation

The vanishing of the literal anti-holomorphic derivative is equivalent to
complex differentiability whenever the function is real differentiable.
On an open set this identifies the kernel with analytic functions. The real
differentiability premise is essential because `fderiv` is totalized by zero.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean

/-- A coordinate anti-holomorphic one-form vanishes exactly when its actual
coefficient vanishes, as witnessed by evaluation at the tangent vector `1`. -/
theorem form01_eq_zero_iff (a : ℂ) : form01 a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hv := congrArg (fun A : ℂ →L[ℝ] ℂ => A 1) h
    simpa [form01] using hv
  · intro h
    simpa only [h, form01] using (zero_smul ℂ dbarz)

/-- Vanishing of the explicit coefficient is the Cauchy--Riemann equation
for the actual continuous real-linear derivative. -/
theorem dbarCoefficient_eq_zero_iff (A : ℂ →L[ℝ] ℂ) :
    dbarCoefficient A = 0 ↔ A Complex.I = Complex.I * A 1 := by
  rw [dbarCoefficient_apply]
  constructor
  · intro h
    have hsum : A 1 + Complex.I * A Complex.I = 0 :=
      (mul_eq_zero.mp h).resolve_left (inv_ne_zero (by norm_num))
    apply sub_eq_zero.mp
    calc
      A Complex.I - Complex.I * A 1 =
          -Complex.I * (A 1 + Complex.I * A Complex.I) := by
        simp only [mul_add, neg_mul, ← mul_assoc, Complex.I_mul_I, neg_neg, one_mul]
        ring
      _ = 0 := by rw [hsum, mul_zero]
  · intro h
    rw [h]
    simp [← mul_assoc, Complex.I_mul_I]

/-- For a real-differentiable function, zero actual local dbar is equivalent
to complex differentiability. Holomorphicity is a conclusion, not input. -/
theorem localDbarForm_eq_zero_iff_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) :
    localDbarForm f z = 0 ↔ DifferentiableAt ℂ f z := by
  rw [localDbarForm, form01_eq_zero_iff, localDbar, dbarCoefficient_eq_zero_iff,
    differentiableAt_complex_iff_differentiableAt_real]
  simp only [hf, true_and, smul_eq_mul]

/-- Pointwise zero dbar on an actual open set is complex differentiability
there, assuming only real differentiability on that set. -/
theorem localDbarForm_eq_zero_on_iff_differentiableOn {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℝ f U) :
    (∀ z ∈ U, localDbarForm f z = 0) ↔ DifferentiableOn ℂ f U := by
  constructor
  · intro h z hz
    exact ((localDbarForm_eq_zero_iff_differentiableAt
      ((hf z hz).differentiableAt (hU.mem_nhds hz))).mp (h z hz)).differentiableWithinAt
  · intro h z hz
    exact (localDbarForm_eq_zero_iff_differentiableAt
      ((hf z hz).differentiableAt (hU.mem_nhds hz))).mpr
      ((h z hz).differentiableAt (hU.mem_nhds hz))

/-- The local kernel on an open set consists exactly of analytic functions.
No smoothness or analyticity outside the open target is required. -/
theorem localDbarForm_eq_zero_on_iff_analyticOnNhd {U : Set ℂ} (hU : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℝ f U) :
    (∀ z ∈ U, localDbarForm f z = 0) ↔ AnalyticOnNhd ℂ f U :=
  (localDbarForm_eq_zero_on_iff_differentiableOn hU hf).trans
    (Complex.analyticOnNhd_iff_differentiableOn hU).symm

end ArithCoh.Archimedean
