module

public import RequestProject.Jorgenson.Degeneration.SpinAngularMeasure

/-! # The unitary half-frame multiplier on the actual angular L² space

Multiplication by the actual unit-modulus half-phase and its reciprocal
preserves Lebesgue L² norms on a full angular turn. The resulting genuine
unitary transports the circle Fourier basis to the spin coefficients.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology

namespace ArithCoh.Jorgenson.Degeneration.Spin

/-- The actual spin angular phase, or its reciprocal for the inverse map. -/
def phaseWeight (inv : Bool) (θ : AngularInterval) : ℂ :=
  if inv then (halfPhase θ.val)⁻¹ else halfPhase θ.val

theorem phaseWeight_norm (inv : Bool) (θ : AngularInterval) : ‖phaseWeight inv θ‖ = 1 := by
  cases inv <;> simp [phaseWeight, halfPhase_norm]

theorem phaseWeight_continuous (inv : Bool) : Continuous (phaseWeight inv) := by
  have hc : Continuous halfPhase := continuous_iff_continuousAt.mpr
    (fun θ => (Cylinder.angularMode_deriv 0 (1 / 2) θ).continuousAt)
  cases inv
  · exact hc.comp continuous_subtype_val
  · exact (hc.comp continuous_subtype_val).inv₀ (fun θ => halfPhase_ne_zero θ.val)

theorem phaseWeight_inverse (inv : Bool) (θ : AngularInterval) :
    phaseWeight (!inv) θ * phaseWeight inv θ = 1 := by
  cases inv <;> simp [phaseWeight, halfPhase_ne_zero]

theorem phase_mul_memLp (inv : Bool) (f : IntervalAngularL2) :
    MemLp (fun θ => phaseWeight inv θ * f θ) 2 angularMeasure :=
  (Lp.memLp f).of_le
    ((phaseWeight_continuous inv).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall (fun θ => by rw [norm_mul, phaseWeight_norm, one_mul]))

/-- Actual multiplication on equivalence classes; its isometry law is proved below. -/
def phaseMultiplier (inv : Bool) : IntervalAngularL2 →ₗᵢ[ℂ] IntervalAngularL2 where
  toFun f := (phase_mul_memLp inv f).toLp (fun θ => phaseWeight inv θ * f θ)
  map_add' f g := by
    apply Lp.ext
    filter_upwards [(phase_mul_memLp inv (f + g)).coeFn_toLp,
      (phase_mul_memLp inv f).coeFn_toLp, (phase_mul_memLp inv g).coeFn_toLp,
      Lp.coeFn_add f g,
      Lp.coeFn_add ((phase_mul_memLp inv f).toLp _) ((phase_mul_memLp inv g).toLp _)]
      with θ h1 h2 h3 h4 h5
    rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply, mul_add]
  map_smul' c f := by
    apply Lp.ext
    filter_upwards [(phase_mul_memLp inv (c • f)).coeFn_toLp,
      (phase_mul_memLp inv f).coeFn_toLp, Lp.coeFn_smul c f,
      Lp.coeFn_smul c ((phase_mul_memLp inv f).toLp _)] with θ h1 h2 h3 h4
    simp only [RingHom.id_apply]
    rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply]
    change phaseWeight inv θ * (c * f θ) = c * (phaseWeight inv θ * f θ)
    ring
  norm_map' f := by
    change ‖(phase_mul_memLp inv f).toLp (fun θ => phaseWeight inv θ * f θ)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def]
    apply congrArg ENNReal.toReal
    exact eLpNorm_congr_norm_ae (Eventually.of_forall fun θ => by
      rw [norm_mul, phaseWeight_norm, one_mul])

theorem coeFn_phaseMultiplier (inv : Bool) (f : IntervalAngularL2) :
    (phaseMultiplier inv f : AngularInterval → ℂ) =ᵐ[angularMeasure]
      fun θ => phaseWeight inv θ * f θ := (phase_mul_memLp inv f).coeFn_toLp

theorem phaseMultiplier_inverse (inv : Bool) (f : IntervalAngularL2) :
    phaseMultiplier (!inv) (phaseMultiplier inv f) = f := by
  apply Lp.ext
  filter_upwards [coeFn_phaseMultiplier (!inv) (phaseMultiplier inv f),
    coeFn_phaseMultiplier inv f] with θ h1 h2
  rw [h1, h2, ← mul_assoc, phaseWeight_inverse, one_mul]

/-- The genuine half-frame twist on one angular turn. -/
def halfPhaseUnitary : IntervalAngularL2 ≃ₗᵢ[ℂ] IntervalAngularL2 where
  toFun := phaseMultiplier false
  invFun := phaseMultiplier true
  left_inv := phaseMultiplier_inverse false
  right_inv := phaseMultiplier_inverse true
  map_add' := (phaseMultiplier false).map_add
  map_smul' := (phaseMultiplier false).map_smul
  norm_map' := (phaseMultiplier false).norm_map

/-- Circle Fourier coefficients are unitarily transported to the actual spin interval. -/
def spinAngularUnitary : CircleAngularL2 ≃ₗᵢ[ℂ] IntervalAngularL2 :=
  circleIntervalUnitary.trans halfPhaseUnitary

end ArithCoh.Jorgenson.Degeneration.Spin
