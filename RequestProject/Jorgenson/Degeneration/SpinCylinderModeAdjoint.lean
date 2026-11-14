module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderCoefficients
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! # The actual mode adjoint is the literal radial Fourier coefficient

Fubini of the original cylinder Hermitian integral identifies the genuine
bounded Hilbert adjoint of mode insertion with the coefficient constructed
from angular integration. This proves the separation projection rather than
assuming a supplied Fourier transform on the product space.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

open Cylinder

theorem cylinderCoefficient_pair_integrable (n : ℤ) (f : RadialL2) (u : CylinderL2) :
    Integrable (fun p : CylinderCoordinates => star (f p.1) *
      (star (angularMode n (1 / 2) p.2.val) * u p)) cylinderMeasure := by
  have h := L2.integrable_inner (𝕜 := ℂ) (cylinderModeEmbedding n f) u
  apply h.congr
  filter_upwards [coeFn_cylinderModeEmbedding n f] with p hp
  rw [hp]
  simp only [RCLike.inner_apply, Complex.star_def, cylinderModeWeight, map_mul]
  ring

/-- Actual Hermitian pairing identity for mode insertion and coefficient extraction. -/
theorem cylinderCoefficient_pairing (n : ℤ) (f : RadialL2) (u : CylinderL2) :
    ⟪cylinderModeEmbedding n f, u⟫_ℂ = ⟪f, cylinderCoefficientL2 n u⟫_ℂ := by
  have hi : Integrable (fun p : ℝ × AngularInterval => star (f p.1) *
      (star (angularMode n (1 / 2) p.2.val) * u p))
      ((volume : Measure ℝ).prod angularMeasure) := cylinderCoefficient_pair_integrable n f u
  calc
    _ = ∫ p : CylinderCoordinates, star (f p.1) *
        (star (angularMode n (1 / 2) p.2.val) * u p) ∂cylinderMeasure := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coeFn_cylinderModeEmbedding n f] with p hp
      rw [hp]
      simp only [RCLike.inner_apply, Complex.star_def, cylinderModeWeight, map_mul]
      ring
    _ = ∫ r : ℝ, ∫ θ : AngularInterval,
        star (f r) * (star (angularMode n (1 / 2) θ.val) * u (r, θ)) ∂angularMeasure := by
      simpa only [cylinderMeasure] using integral_prod _ hi
    _ = ∫ r : ℝ, star (f r) * cylinderCoefficient n u r := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun r => integral_const_mul _ _)
    _ = _ := by
      rw [radial_inner_integral]
      apply integral_congr_ae
      filter_upwards [coeFn_cylinderCoefficientL2 n u] with r hr
      rw [hr]

/-- The actual bounded mode adjoint is exactly the proved angular-integral projection. -/
theorem cylinderModeEmbedding_adjoint (n : ℤ) (u : CylinderL2) :
    (cylinderModeEmbedding n).toContinuousLinearMap.adjoint u = cylinderCoefficientL2 n u := by
  apply ext_inner_left ℂ
  intro f
  exact ((cylinderModeEmbedding n).toContinuousLinearMap.adjoint_inner_right f u).trans
    (cylinderCoefficient_pairing n f u)

/-- Orthogonality against one genuine mode subspace kills that actual coefficient. -/
theorem cylinderCoefficientL2_eq_zero (n : ℤ) (u : CylinderL2)
    (hu : ∀ f : RadialL2, ⟪cylinderModeEmbedding n f, u⟫_ℂ = 0) : cylinderCoefficientL2 n u = 0 := by
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← cylinderCoefficient_pairing]
  exact hu _

end ArithCoh.Jorgenson.Degeneration.Spin
