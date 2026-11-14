module

public import RequestProject.Jorgenson.Degeneration.SpinAngularFourier

/-! # Reconstruction of genuine spin sections from angular L² coefficients

Every coefficient on a full angular turn extends to the actual anti-periodic
covering section by its half-frame twist. Restriction recovers its exact chosen
representative. Conversely an actual anti-periodic coefficient with finite L²
norm is recovered in that norm and has the proved half-mode expansion.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

/-- The genuine quotient representative returns the same point of the fundamental interval. -/
theorem intervalRepresentative_coe (θ : AngularInterval) :
    circleIntervalEquiv (θ.val : AddCircle (1 : ℝ)) = θ := by
  change AddCircle.equivIoc 1 0 (θ.val : AddCircle (1 : ℝ)) = θ
  exact AddCircle.equivIoc_coe_eq θ.property

/-- Actual anti-periodic extension of an angular L² representative. -/
def extendAngular (f : IntervalAngularL2) : antiCoefficients :=
  liftCoefficient (fun q => f (circleIntervalEquiv q) / halfPhase (circleIntervalEquiv q).val)

theorem extendAngular_restrict (f : IntervalAngularL2) (θ : AngularInterval) :
    extendAngular f θ.val = f θ := by
  rw [extendAngular, liftCoefficient_apply, intervalRepresentative_coe]
  exact mul_div_cancel₀ _ (halfPhase_ne_zero θ.val)

theorem extendAngular_deck (f : IntervalAngularL2) (θ : ℝ) :
    extendAngular f (θ + 1) = -extendAngular f θ := (extendAngular f).property θ

/-- Hilbert class of an actual anti-periodic coefficient, measured on a full turn. -/
def angularClass (F : antiCoefficients)
    (hF : MemLp (fun θ : AngularInterval => F θ.val) 2 angularMeasure) : IntervalAngularL2 :=
  hF.toLp (fun θ : AngularInterval => F θ.val)

theorem coeFn_angularClass (F : antiCoefficients)
    (hF : MemLp (fun θ : AngularInterval => F θ.val) 2 angularMeasure) :
    (angularClass F hF : AngularInterval → ℂ) =ᵐ[angularMeasure]
      fun θ => F θ.val := hF.coeFn_toLp

theorem extendAngular_memLp (f : IntervalAngularL2) :
    MemLp (fun θ : AngularInterval => extendAngular f θ.val) 2 angularMeasure :=
  (memLp_congr_ae (Eventually.of_forall fun θ => (extendAngular_restrict f θ).symm)).mp
    (Lp.memLp f)

theorem angularClass_extend (f : IntervalAngularL2) :
    angularClass (extendAngular f) (extendAngular_memLp f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_angularClass (extendAngular f) (extendAngular_memLp f)] with θ hθ
  exact hθ.trans (extendAngular_restrict f θ)

theorem extendAngular_class (F : antiCoefficients)
    (hF : MemLp (fun θ : AngularInterval => F θ.val) 2 angularMeasure) :
    (fun θ : AngularInterval => extendAngular (angularClass F hF) θ.val) =ᵐ[angularMeasure]
      fun θ => F θ.val := by
  simpa only [extendAngular_restrict] using coeFn_angularClass F hF

/-- The literal Fourier integral of an original spin section is the Hilbert coefficient. -/
theorem angularClass_coeff (F : antiCoefficients)
    (hF : MemLp (fun θ : AngularInterval => F θ.val) 2 angularMeasure) (n : ℤ) :
    spinAngularCoeff (angularClass F hF) n =
      ∫ θ : AngularInterval, star (angularMode n (1 / 2) θ.val) * F θ.val ∂angularMeasure := by
  apply integral_congr_ae
  filter_upwards [coeFn_angularClass F hF] with θ hθ
  rw [hθ]

/-- Actual spin sections have the complete half-integral Fourier expansion. -/
theorem angularClass_expansion (F : antiCoefficients)
    (hF : MemLp (fun θ : AngularInterval => F θ.val) 2 angularMeasure) :
    HasSum (fun n =>
      (∫ θ : AngularInterval, star (angularMode n (1 / 2) θ.val) * F θ.val ∂angularMeasure) •
        spinAngularBasis n) (angularClass F hF) := by
  simp only [← angularClass_coeff F hF]
  exact spinAngularCoeff_hasSum (angularClass F hF)

end ArithCoh.Jorgenson.Degeneration.Spin
