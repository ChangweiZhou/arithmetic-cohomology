module

public import RequestProject.Jorgenson.Degeneration.SpinCylinderPhysicalUnitary

/-! # Actual spin covering sections and fundamental-interval coefficients

The deck law is part of the section type. Extension and restriction are
proved inverse, using the actual angular quotient and half-frame phase.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology

namespace ArithCoh.Jorgenson.Degeneration.Spin

abbrev CylinderCoverSections := ℝ → antiCoefficients

theorem circleInterval_repr_coe (θ : AngularInterval) :
    circleIntervalEquiv (θ.val : AddCircle (1 : ℝ)) = θ := by
  change circleIntervalEquiv (circleIntervalEquiv.symm θ) = θ
  exact circleIntervalEquiv.apply_symm_apply θ

theorem circleInterval_coe_repr (q : AddCircle (1 : ℝ)) :
    ((circleIntervalEquiv q).val : AddCircle (1 : ℝ)) = q := by
  change circleIntervalEquiv.symm (circleIntervalEquiv q) = q
  exact circleIntervalEquiv.symm_apply_apply q

/-- Extend the actual fundamental-interval coefficient using the genuine spin phase. -/
def extendCylinderCoefficient (f : CylinderCoordinates → ℂ) : CylinderCoverSections :=
  fun r => liftCoefficient (fun q => f (r, circleIntervalEquiv q) /
    halfPhase (circleIntervalEquiv q).val)

def restrictCylinderCoefficient (F : CylinderCoverSections) (p : CylinderCoordinates) : ℂ :=
  F p.1 p.2.val

theorem extendCylinderCoefficient_deck (f : CylinderCoordinates → ℂ) (r θ : ℝ) :
    extendCylinderCoefficient f r (θ + 1) = -extendCylinderCoefficient f r θ :=
  (extendCylinderCoefficient f r).property θ

theorem restrict_extendCylinderCoefficient (f : CylinderCoordinates → ℂ) :
    restrictCylinderCoefficient (extendCylinderCoefficient f) = f := by
  funext p
  rcases p with ⟨r, θ⟩
  simp only [restrictCylinderCoefficient, extendCylinderCoefficient, liftCoefficient_apply,
    circleInterval_repr_coe]
  exact mul_div_cancel₀ _ (halfPhase_ne_zero θ.val)

theorem extend_restrictCylinderCoefficient (F : CylinderCoverSections) :
    extendCylinderCoefficient (restrictCylinderCoefficient F) = F := by
  funext r
  apply Subtype.ext
  funext θ
  simp only [extendCylinderCoefficient, liftCoefficient_apply, restrictCylinderCoefficient]
  have hd := descendCoefficient_coe (F r) (circleIntervalEquiv (θ : AddCircle (1 : ℝ))).val
  rw [circleInterval_coe_repr] at hd
  rw [← hd, descendCoefficient_coe]
  exact mul_div_cancel₀ _ (halfPhase_ne_zero θ)

/-- This is a correspondence with actual sections obeying the spin deck law. -/
def cylinderCoverCoefficientEquiv :
    (CylinderCoordinates → ℂ) ≃ₗ[ℂ] CylinderCoverSections where
  toFun := extendCylinderCoefficient
  invFun := restrictCylinderCoefficient
  left_inv := restrict_extendCylinderCoefficient
  right_inv := extend_restrictCylinderCoefficient
  map_add' f g := by
    funext r
    apply Subtype.ext
    funext θ
    change halfPhase θ * ((f (r, circleIntervalEquiv (θ : AddCircle (1 : ℝ))) +
      g (r, circleIntervalEquiv (θ : AddCircle (1 : ℝ)))) /
        halfPhase (circleIntervalEquiv (θ : AddCircle (1 : ℝ))).val) =
      halfPhase θ * (f (r, circleIntervalEquiv (θ : AddCircle (1 : ℝ))) /
        halfPhase (circleIntervalEquiv (θ : AddCircle (1 : ℝ))).val) +
      halfPhase θ * (g (r, circleIntervalEquiv (θ : AddCircle (1 : ℝ))) /
        halfPhase (circleIntervalEquiv (θ : AddCircle (1 : ℝ))).val)
    rw [add_div, mul_add]
  map_smul' c f := by
    funext r
    apply Subtype.ext
    funext θ
    change halfPhase θ * ((c * f (r, circleIntervalEquiv (θ : AddCircle (1 : ℝ)))) /
        halfPhase (circleIntervalEquiv (θ : AddCircle (1 : ℝ))).val) =
      c * (halfPhase θ * (f (r, circleIntervalEquiv (θ : AddCircle (1 : ℝ))) /
        halfPhase (circleIntervalEquiv (θ : AddCircle (1 : ℝ))).val))
    ring

/-- Every actual geometric L² class has a spin-deck representative on the whole cover. -/
def physicalCoverRepresentative (f : PhysicalCylinderL2) : CylinderCoverSections :=
  extendCylinderCoefficient f

theorem physicalCoverRepresentative_restrict (f : PhysicalCylinderL2) :
    restrictCylinderCoefficient (physicalCoverRepresentative f) = (f : CylinderCoordinates → ℂ) :=
  restrict_extendCylinderCoefficient f

/-- The representative is genuinely measurable on the entire angular covering. -/
theorem physicalCoverRepresentative_measurable (f : PhysicalCylinderL2) :
    Measurable (fun p : ℝ × ℝ => physicalCoverRepresentative f p.1 p.2) := by
  have hq : Measurable (fun p : ℝ × ℝ => (p.2 : AddCircle (1 : ℝ))) := by fun_prop
  have hr := circleIntervalEquiv.measurable.comp hq
  have hp : Measurable halfPhase :=
    (continuous_iff_continuousAt.mpr
      (fun θ => (Cylinder.angularMode_deriv 0 (1 / 2) θ).continuousAt)).measurable
  change Measurable (fun p : ℝ × ℝ => halfPhase p.2 *
    (f (p.1, circleIntervalEquiv (p.2 : AddCircle (1 : ℝ))) /
      halfPhase (circleIntervalEquiv (p.2 : AddCircle (1 : ℝ))).val))
  exact (hp.comp measurable_snd).mul
    (((Lp.stronglyMeasurable f).measurable.comp (measurable_fst.prodMk hr)).div
      (hp.comp (measurable_subtype_coe.comp hr)))

end ArithCoh.Jorgenson.Degeneration.Spin
