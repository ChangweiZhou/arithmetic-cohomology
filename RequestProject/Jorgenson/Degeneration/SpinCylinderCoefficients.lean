module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderSections

/-! # Actual radial Fourier coefficient functions of cylinder spin sections

Coefficients are literal angular integrals of the original product L²
representative. Fubini gives almost-everywhere angular L² slices; their proved
half-mode basis gives the coefficient bound. It follows that every coefficient
is a genuine radial L² function, without an assumed separation theorem.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

def cylinderCoefficient (n : ℤ) (u : CylinderL2) (r : ℝ) : ℂ :=
  ∫ θ : AngularInterval, star (angularMode n (1 / 2) θ.val) * u (r, θ) ∂angularMeasure

theorem cylinderCoefficient_stronglyMeasurable (n : ℤ) (u : CylinderL2) :
    StronglyMeasurable (cylinderCoefficient n u) := by
  have hm : StronglyMeasurable (fun p : CylinderCoordinates =>
      star (cylinderModeWeight n p) * u p) :=
    ((Complex.continuous_conj.comp (cylinderModeWeight_continuous n)).stronglyMeasurable).mul
      (Lp.stronglyMeasurable u)
  exact hm.integral_prod_right'

theorem cylinderCoefficient_eq_section (n : ℤ) (u : CylinderL2) (r : ℝ)
    (h : MemLp (fun θ : AngularInterval => u (r, θ)) 2 angularMeasure) :
    cylinderCoefficient n u r = spinAngularCoeff (cylinderSection u r) n := by
  apply integral_congr_ae
  filter_upwards [coeFn_cylinderSection u r h] with θ hθ
  rw [hθ]

/-- Cauchy–Schwarz in the actual angular half-mode basis. -/
theorem cylinderCoefficient_norm_le (n : ℤ) (u : CylinderL2) (r : ℝ)
    (h : MemLp (fun θ : AngularInterval => u (r, θ)) 2 angularMeasure) :
    ‖cylinderCoefficient n u r‖ ≤ ‖cylinderSection u r‖ := by
  rw [cylinderCoefficient_eq_section n u r h, spinAngularCoeff_eq_repr,
    HilbertBasis.repr_apply_apply]
  have hi := norm_inner_le_norm (𝕜 := ℂ) (spinAngularBasis n) (cylinderSection u r)
  simpa only [spinAngularBasis_orthonormal.norm_eq_one n, one_mul] using hi

theorem cylinderCoefficient_sq_le_energy (n : ℤ) (u : CylinderL2) (r : ℝ)
    (h : MemLp (fun θ : AngularInterval => u (r, θ)) 2 angularMeasure) :
    ‖cylinderCoefficient n u r‖ ^ 2 ≤ cylinderSectionEnergy u r := by
  rw [← cylinderSection_norm_sq u r h]
  have hb := cylinderCoefficient_norm_le n u r h
  nlinarith [norm_nonneg (cylinderCoefficient n u r), norm_nonneg (cylinderSection u r)]

theorem cylinderCoefficient_memLp (n : ℤ) (u : CylinderL2) :
    MemLp (cylinderCoefficient n u) 2 (volume : Measure ℝ) := by
  apply (memLp_two_iff_integrable_sq_norm
    (cylinderCoefficient_stronglyMeasurable n u).aestronglyMeasurable).mpr
  apply (cylinderSectionEnergy_integrable u).mono'
    ((cylinderCoefficient_stronglyMeasurable n u).norm.pow 2).aestronglyMeasurable
  filter_upwards [cylinderSection_memLp_ae u] with r hr
  simpa only [Real.norm_eq_abs, Pi.pow_apply, abs_sq] using cylinderCoefficient_sq_le_energy n u r hr

/-- The actual radial Hilbert coefficient, with its literal integral representative. -/
def cylinderCoefficientL2 (n : ℤ) (u : CylinderL2) : RadialL2 :=
  (cylinderCoefficient_memLp n u).toLp (cylinderCoefficient n u)

theorem coeFn_cylinderCoefficientL2 (n : ℤ) (u : CylinderL2) :
    (cylinderCoefficientL2 n u : ℝ → ℂ) =ᵐ[(volume : Measure ℝ)] cylinderCoefficient n u :=
  (cylinderCoefficient_memLp n u).coeFn_toLp

end ArithCoh.Jorgenson.Degeneration.Spin
