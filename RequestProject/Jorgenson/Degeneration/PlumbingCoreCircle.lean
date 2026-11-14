module

public import RequestProject.Jorgenson.Degeneration.PlumbingNeckMetric
public import RequestProject.Jorgenson.Degeneration.CylinderAngularModes
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The actual core circle and its exact annular metric length

The core circle is an actual curve in the neck and hence in the constructed
plumbing fiber. Its length is computed from the explicit smooth grafted
annular density and the actual derivative of the complex-coordinate curve.
Global tensor gluing and the geodesic statement are separate obligations.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Degeneration.Cylinder

def Parameter.coreRadius (τ : Parameter) : ℝ := Real.sqrt ‖τ.value‖

theorem Parameter.coreRadius_pos (τ : Parameter) : 0 < τ.coreRadius :=
  Real.sqrt_pos.mpr (norm_pos_iff.mpr τ.nonzero)

theorem Parameter.coreRadius_lt_quarter (τ : Parameter) : τ.coreRadius < (1 / 4 : ℝ) := by
  apply (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1 / 4)).mpr
  norm_num
  exact τ.small

theorem Parameter.norm_lt_coreRadius (τ : Parameter) : ‖τ.value‖ < τ.coreRadius := by
  apply (Real.lt_sqrt (norm_nonneg τ.value)).mpr
  have hp := norm_pos_iff.mpr τ.nonzero
  nlinarith [τ.small]

theorem Parameter.coreRadius_log (τ : Parameter) : Real.log τ.coreRadius = -τ.logLength / 2 := by
  rw [Parameter.coreRadius, Real.log_sqrt (norm_nonneg τ.value)]
  simp [Parameter.logLength]

/-- The core is parametrized once around, with t of period one. -/
def corePoint (τ : Parameter) (t : ℝ) : ℂ := (τ.coreRadius : ℂ) * angularMode 1 0 t

theorem corePoint_norm (τ : Parameter) (t : ℝ) : ‖corePoint τ t‖ = τ.coreRadius := by
  simp only [corePoint, norm_mul, angularMode_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos τ.coreRadius_pos]

theorem corePoint_mem (τ : Parameter) (t : ℝ) : corePoint τ t ∈ τ.neck := by
  change ‖τ.value‖ < ‖corePoint τ t‖ ∧ ‖corePoint τ t‖ < 1
  rw [corePoint_norm]
  exact ⟨τ.norm_lt_coreRadius, by linarith [τ.coreRadius_lt_quarter]⟩

theorem corePoint_ne_zero (τ : Parameter) (t : ℝ) : corePoint τ t ≠ 0 := by
  rw [← norm_pos_iff, corePoint_norm]
  exact τ.coreRadius_pos

theorem corePoint_periodic (τ : Parameter) (t : ℝ) : corePoint τ (t + 1) = corePoint τ t := by
  simp [corePoint, angularMode_translate]

theorem corePoint_hasDerivAt (τ : Parameter) (t : ℝ) :
    HasDerivAt (corePoint τ) (corePoint τ t * ((2 * Real.pi : ℝ) * Complex.I)) t := by
  convert (angularMode_deriv 1 0 t).const_mul (τ.coreRadius : ℂ) using 1
  simp only [corePoint, frequency, Int.cast_one, add_zero, mul_one, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

theorem corePoint_deriv_norm (τ : Parameter) (t : ℝ) :
    ‖deriv (corePoint τ) t‖ = τ.coreRadius * (2 * Real.pi) := by
  rw [(corePoint_hasDerivAt τ t).deriv, norm_mul, corePoint_norm, norm_mul,
    Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (mul_pos (by norm_num) Real.pi_pos)]

theorem corePoint_continuous (τ : Parameter) : Continuous (corePoint τ) :=
  continuous_iff_continuousAt.mpr fun t => (corePoint_hasDerivAt τ t).continuousAt

theorem corePoint_swap_norm (τ : Parameter) (t : ℝ) :
    ‖neckSwap τ (corePoint τ t)‖ = τ.coreRadius := by
  rw [neckSwap, norm_div, corePoint_norm]
  apply (div_eq_iff τ.coreRadius_pos.ne').mpr
  have h := Real.sq_sqrt (norm_nonneg τ.value)
  dsimp [Parameter.coreRadius]
  nlinarith [h]

/-- The graft is the exact model on the actual core, for any backgrounds. -/
theorem core_neckDensity (τ : Parameter) (A₁ A₂ : ℂ → ℝ) (t : ℝ) :
    neckDensity τ A₁ A₂ (corePoint τ t) = ((Real.pi / τ.logLength) / τ.coreRadius) ^ 2 := by
  rw [neckDensity_central τ A₁ A₂ (corePoint_mem τ t)
    (by rw [corePoint_norm]; exact τ.coreRadius_lt_quarter.le)
    (by rw [corePoint_swap_norm]; exact τ.coreRadius_lt_quarter.le)]
  unfold neckModelDensity
  rw [corePoint_norm, τ.coreRadius_log, modelDensity, Collar.core_lam τ.logLength_pos]
  exact (div_pow _ _ _).symm

/-- Arc speed in the actual complex-coordinate annular metric. -/
def coreSpeed (τ : Parameter) (A₁ A₂ : ℂ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (neckDensity τ A₁ A₂ (corePoint τ t)) * ‖deriv (corePoint τ) t‖

theorem coreSpeed_exact (τ : Parameter) (A₁ A₂ : ℂ → ℝ) (t : ℝ) :
    coreSpeed τ A₁ A₂ t = 2 * Real.pi * (Real.pi / τ.logLength) := by
  unfold coreSpeed
  rw [core_neckDensity, corePoint_deriv_norm,
    Real.sqrt_sq (div_nonneg (div_pos Real.pi_pos τ.logLength_pos).le τ.coreRadius_pos.le)]
  field_simp [τ.coreRadius_pos.ne', τ.logLength_pos.ne']

/-- The length of the actual core circle in the explicit annular density. -/
theorem core_annular_length (τ : Parameter) (A₁ A₂ : ℂ → ℝ) :
    (∫ t in (0 : ℝ)..1, coreSpeed τ A₁ A₂ t) = 2 * Real.pi * (Real.pi / τ.logLength) := by
  have h : coreSpeed τ A₁ A₂ = fun _ => 2 * Real.pi * (Real.pi / τ.logLength) :=
    funext (coreSpeed_exact τ A₁ A₂)
  rw [h, intervalIntegral.integral_const]
  simp

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- The same actual circle, mapped into the constructed compact fiber. -/
def coreCurve (B : BaseCharts X) (τ : Parameter) (t : ℝ) : Fiber B τ :=
  neckInclusion B τ ⟨corePoint τ t, corePoint_mem τ t⟩

theorem coreCurve_continuous (B : BaseCharts X) (τ : Parameter) : Continuous (coreCurve B τ) :=
  (neck_openEmbedding B τ).continuous.comp ((corePoint_continuous τ).subtype_mk (corePoint_mem τ))

theorem coreCurve_periodic (B : BaseCharts X) (τ : Parameter) (t : ℝ) :
    coreCurve B τ (t + 1) = coreCurve B τ t := by
  apply congrArg (neckInclusion B τ)
  exact Subtype.ext (corePoint_periodic τ t)

end ArithCoh.Jorgenson.Degeneration.Plumbing
