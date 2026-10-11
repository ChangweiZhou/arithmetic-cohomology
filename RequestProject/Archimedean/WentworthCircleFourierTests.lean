module

public import RequestProject.Archimedean.WentworthCircleComplexDerivative

set_option autoImplicit false

/-! Genuine periodic C¹ tests realize every signed circle Fourier mode. -/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthCircle
open MeasureTheory

/-- A Fourier mode regarded as an actual periodic function of the real angle. -/
def fourierTest (n : ℤ) (θ : ℝ) : ℂ := fourier n (θ : Angle)

theorem fourierTest_periodic (n : ℤ) :
    Function.Periodic (fourierTest n) (2 * Real.pi) := by
  intro θ
  simp only [fourierTest, AddCircle.coe_add_period]

theorem fourierTest_hasDerivAt (n : ℤ) (θ : ℝ) :
    HasDerivAt (fourierTest n) ((Complex.I * (n : ℂ)) * fourierTest n θ) θ := by
  have he : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
      Complex.I * (n : ℂ) := by
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  simpa only [he, fourierTest] using hasDerivAt_fourier (2 * Real.pi) n θ

theorem fourierTest_contDiff (n : ℤ) : ContDiff ℝ 1 (fourierTest n) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun θ => (fourierTest_hasDerivAt n θ).differentiableAt, ?_⟩
  have he : deriv (fourierTest n) = fun θ => (Complex.I * (n : ℂ)) * fourierTest n θ :=
    funext fun θ => (fourierTest_hasDerivAt n θ).deriv
  rw [he]
  exact continuous_const.mul
    ((fourier n).continuous.comp (AddCircle.continuous_mk' (2 * Real.pi)))

/-- The test's actual quotient L² class is precisely the Hilbert Fourier mode. -/
theorem traceC_fourierTest (n : ℤ) :
    traceC (fourierTest n) (fourierTest_contDiff n).continuous (fourierTest_periodic n) = mode n := by
  exact (traceC_eq_toLp (fourierTest n) (fourierTest_contDiff n).continuous
    (fourierTest_periodic n) (fourier n) (fun _ => rfl)).trans
    (congrFun (coe_fourierBasis (T := 2 * Real.pi)) n).symm

/-- The derivative test is the actual derivative, with its signed integer factor. -/
theorem derivativeTraceC_fourierTest (n : ℤ) :
    derivativeTraceC (fourierTest n) (fourierTest_contDiff n) (fourierTest_periodic n) =
      (Complex.I * (n : ℂ)) • mode n := by
  unfold derivativeTraceC
  rw [traceC_eq_toLp _ _ _ ((Complex.I * (n : ℂ)) • (fourier n)) (by
    intro θ
    exact (fourierTest_hasDerivAt n θ).deriv)]
  rw [map_smul]
  congr 1
  exact (congrFun (coe_fourierBasis (T := 2 * Real.pi)) n).symm

end ArithCoh.Archimedean.WentworthCircle
end
