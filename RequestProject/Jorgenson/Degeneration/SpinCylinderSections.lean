module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderOrthogonality

/-! # Genuine angular L² sections of cylinder coefficients

Fubini applied to the actual squared norm proves that almost every radial
slice belongs to the angular Hilbert space. Its energy is the literal angular
integral. No slice-integrability or product-space identification is supplied.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology InnerProductSpace

namespace ArithCoh.Jorgenson.Degeneration.Spin

theorem cylinder_norm_sq_integrable (u : CylinderL2) :
    Integrable (fun p : CylinderCoordinates => ‖u p‖ ^ 2) cylinderMeasure :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)

theorem cylinderSection_stronglyMeasurable (u : CylinderL2) (r : ℝ) :
    StronglyMeasurable (fun θ : AngularInterval => u (r, θ)) :=
  (Lp.stronglyMeasurable u).comp_measurable (measurable_const.prodMk measurable_id)

theorem cylinderSection_memLp_ae (u : CylinderL2) :
    ∀ᵐ r ∂(volume : Measure ℝ), MemLp (fun θ : AngularInterval => u (r, θ)) 2 angularMeasure := by
  have hnorm : Integrable (fun p : ℝ × AngularInterval => ‖u p‖ ^ 2)
      ((volume : Measure ℝ).prod angularMeasure) := cylinder_norm_sq_integrable u
  filter_upwards [hnorm.prod_right_ae] with r hr
  exact (memLp_two_iff_integrable_sq_norm
    (cylinderSection_stronglyMeasurable u r).aestronglyMeasurable).mpr hr

/-- The actual angular slice class where it exists; the null exceptional set is sent to zero. -/
def cylinderSection (u : CylinderL2) (r : ℝ) : IntervalAngularL2 := by
  classical
  exact if h : MemLp (fun θ : AngularInterval => u (r, θ)) 2 angularMeasure
    then h.toLp (fun θ : AngularInterval => u (r, θ)) else 0

theorem coeFn_cylinderSection (u : CylinderL2) (r : ℝ)
    (h : MemLp (fun θ : AngularInterval => u (r, θ)) 2 angularMeasure) :
    (cylinderSection u r : AngularInterval → ℂ) =ᵐ[angularMeasure]
      fun θ => u (r, θ) := by
  classical
  simp only [cylinderSection, dif_pos h]
  exact h.coeFn_toLp

def cylinderSectionEnergy (u : CylinderL2) (r : ℝ) : ℝ :=
  ∫ θ : AngularInterval, ‖u (r, θ)‖ ^ 2 ∂angularMeasure

theorem cylinderSectionEnergy_integrable (u : CylinderL2) :
    Integrable (cylinderSectionEnergy u) (volume : Measure ℝ) := by
  have hnorm : Integrable (fun p : ℝ × AngularInterval => ‖u p‖ ^ 2)
      ((volume : Measure ℝ).prod angularMeasure) := cylinder_norm_sq_integrable u
  exact hnorm.integral_prod_left

theorem angularL2_norm_sq (g : IntervalAngularL2) :
    ‖g‖ ^ 2 = ∫ θ : AngularInterval, ‖g θ‖ ^ 2 ∂angularMeasure := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem cylinderSection_norm_sq (u : CylinderL2) (r : ℝ)
    (h : MemLp (fun θ : AngularInterval => u (r, θ)) 2 angularMeasure) :
    ‖cylinderSection u r‖ ^ 2 = cylinderSectionEnergy u r := by
  rw [angularL2_norm_sq]
  apply integral_congr_ae
  filter_upwards [coeFn_cylinderSection u r h] with θ hθ
  rw [hθ]

end ArithCoh.Jorgenson.Degeneration.Spin
