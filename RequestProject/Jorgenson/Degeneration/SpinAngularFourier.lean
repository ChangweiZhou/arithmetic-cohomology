module

public import RequestProject.Jorgenson.Degeneration.SpinAngularUnitary

/-! # Complete half-integral Fourier basis of actual angular spin coefficients

The genuine quotient-to-interval and half-frame unitaries transport Mathlib's
complete circle Fourier basis. Its vectors are proved to be the actual
anti-periodic half-modes. Coefficients are the literal Hermitian integrals,
and their series converges in the actual angular L² space, with Parseval.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder
local instance angularFourierPeriodPositive : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

theorem coeFn_spinAngularUnitary (f : CircleAngularL2) :
    (spinAngularUnitary f : AngularInterval → ℂ) =ᵐ[angularMeasure]
      fun θ => halfPhase θ.val * f (θ.val : AddCircle (1 : ℝ)) := by
  filter_upwards [coeFn_phaseMultiplier false (circleToInterval f),
    Lp.coeFn_compMeasurePreserving f intervalCircle_measurePreserving] with θ h1 h2
  exact h1.trans (by simpa only [phaseWeight, Bool.false_eq_true, if_false,
    Function.comp_apply] using congrArg (fun z : ℂ => halfPhase θ.val * z) h2)

/-- Complete Hilbert basis transported through the actual spin angular unitary. -/
def spinAngularBasis : HilbertBasis ℤ ℂ IntervalAngularL2 :=
  ⟨spinAngularUnitary.symm.trans (fourierBasis (T := (1 : ℝ))).repr⟩

theorem spinAngularBasis_apply (n : ℤ) :
    spinAngularBasis n = spinAngularUnitary (fourierBasis (T := (1 : ℝ)) n) := rfl

/-- The actual basis vectors are exactly the genuine half-integral modes. -/
theorem coeFn_spinAngularBasis (n : ℤ) :
    (spinAngularBasis n : AngularInterval → ℂ) =ᵐ[angularMeasure]
      fun θ => angularMode n (1 / 2) θ.val := by
  rw [spinAngularBasis_apply, coe_fourierBasis]
  have hF := intervalCircle_measurePreserving.quasiMeasurePreserving.ae_eq_comp
    (coeFn_fourierLp 2 (T := (1 : ℝ)) n)
  have hU := coeFn_spinAngularUnitary (fourierBasis (T := (1 : ℝ)) n)
  rw [coe_fourierBasis] at hU
  filter_upwards [hU, hF] with θ hu hf
  rw [hu]
  change fourierLp 2 n (circleIntervalEquiv.symm θ) = fourier n (circleIntervalEquiv.symm θ) at hf
  change halfPhase θ.val * fourierLp 2 n (circleIntervalEquiv.symm θ) = _
  rw [hf]
  exact liftCoefficient_fourier n θ.val

/-- Literal integral coefficient of an angular spin section, on one actual turn. -/
def spinAngularCoeff (f : IntervalAngularL2) (n : ℤ) : ℂ :=
  ∫ θ : AngularInterval, star (angularMode n (1 / 2) θ.val) * f θ ∂angularMeasure

theorem spinAngularCoeff_eq_repr (f : IntervalAngularL2) (n : ℤ) :
    spinAngularCoeff f n = spinAngularBasis.repr f n := by
  rw [HilbertBasis.repr_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_spinAngularBasis n] with θ hθ
  rw [hθ]
  simp only [RCLike.inner_apply, Complex.star_def, mul_comm]

theorem spinAngularBasis_orthonormal : Orthonormal ℂ spinAngularBasis :=
  spinAngularBasis.orthonormal

theorem spinAngularBasis_complete :
    (Submodule.span ℂ (Set.range spinAngularBasis)).topologicalClosure = ⊤ :=
  spinAngularBasis.dense_span

/-- Every actual angular L² spin coefficient has its convergent half-mode expansion. -/
theorem spinAngularCoeff_hasSum (f : IntervalAngularL2) :
    HasSum (fun n => spinAngularCoeff f n • spinAngularBasis n) f := by
  simp only [spinAngularCoeff_eq_repr]
  exact spinAngularBasis.hasSum_repr f

/-- Parseval for the actual anti-periodic angular spin coefficients. -/
theorem spinAngularCoeff_parseval (f : IntervalAngularL2) :
    HasSum (fun n => ‖spinAngularCoeff f n‖ ^ 2) (‖f‖ ^ 2) := by
  have h := lp.hasSum_norm (p := (2 : ENNReal)) (by norm_num) (spinAngularBasis.repr f)
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometryEquiv.norm_map,
    spinAngularCoeff_eq_repr] using h

end ArithCoh.Jorgenson.Degeneration.Spin
