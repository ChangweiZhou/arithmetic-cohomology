module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderModeAdjoint

/-! # Separation completeness in the actual cylinder product space

The coefficient functions and actual angular completeness show that a
cylinder L² section with all radial Fourier coefficients zero vanishes.
This is the key density theorem for assembling the cylinder spin operator.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- The actual product-space section is detected by its genuine radial Fourier coefficients. -/
theorem cylinder_eq_zero_of_coefficients (u : CylinderL2)
    (hu : ∀ n : ℤ, cylinderCoefficientL2 n u = 0) : u = 0 := by
  have hn : ∀ n : ℤ, ∀ᵐ r ∂(volume : Measure ℝ), cylinderCoefficient n u r = 0 := by
    intro n
    have hz := (Lp.eq_zero_iff_ae_eq_zero).mp (hu n)
    simpa only [Pi.zero_apply] using (coeFn_cylinderCoefficientL2 n u).symm.trans hz
  have hall : ∀ᵐ r ∂(volume : Measure ℝ), ∀ n : ℤ, cylinderCoefficient n u r = 0 :=
    ae_all_iff.mpr hn
  have hsections : ∀ᵐ r ∂(volume : Measure ℝ), cylinderSection u r = 0 := by
    filter_upwards [cylinderSection_memLp_ae u, hall] with r hr hc
    apply spinAngularBasis.repr.injective
    have hrepr : spinAngularBasis.repr (cylinderSection u r) = 0 := by
      apply lp.ext
      funext n
      change spinAngularBasis.repr (cylinderSection u r) n = 0
      rw [← spinAngularCoeff_eq_repr, ← cylinderCoefficient_eq_section n u r hr]
      exact hc n
    simpa only [map_zero] using hrepr
  have hzsections : ∀ᵐ r ∂(volume : Measure ℝ),
      ∀ᵐ θ ∂angularMeasure, u (r, θ) = 0 := by
    filter_upwards [cylinderSection_memLp_ae u, hsections] with r hr hs
    have hz := (Lp.eq_zero_iff_ae_eq_zero).mp hs
    simpa only [Pi.zero_apply] using (coeFn_cylinderSection u r hr).symm.trans hz
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  have hm : MeasurableSet {p : CylinderCoordinates | u p = (0 : ℂ)} :=
    measurableSet_eq_fun (Lp.stronglyMeasurable u).measurable measurable_const
  change ∀ᵐ p ∂(volume : Measure ℝ).prod angularMeasure, u p = 0
  exact (Measure.ae_prod_iff_ae_ae hm).mpr hzsections

/-- Orthogonality against all actual separated spin modes forces the section to vanish. -/
theorem cylinder_eq_zero_of_mode_orthogonal (u : CylinderL2)
    (hu : ∀ (n : ℤ) (f : RadialL2), ⟪cylinderModeEmbedding n f, u⟫_ℂ = 0) : u = 0 :=
  cylinder_eq_zero_of_coefficients u (fun n => cylinderCoefficientL2_eq_zero n u (hu n))

end ArithCoh.Jorgenson.Degeneration.Spin
