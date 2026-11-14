module

public import RequestProject.Jorgenson.Degeneration.PlumbingGraftedMetric
public import RequestProject.Jorgenson.Degeneration.CollarFermiBridge

/-! # The hyperbolic neighborhood in the actual grafted metric

An explicit exponential log-polar map pulls the actual grafted tensor back
to the collar metric on an open band containing the core. Composing with
the already checked Fermi change gives dr²+ℓ²cosh²(r)dθ² there.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff

namespace ArithCoh.Jorgenson.Degeneration.Plumbing

open ArithCoh.Jorgenson.Degeneration.Conformal

/-- Exponential covering coordinate of the annulus, with angular period 2π. -/
def logPolarPoint (s θ : ℝ) : ℂ := Complex.exp ((s : ℂ) + (θ : ℂ) * Complex.I)

theorem logPolarPoint_norm (s θ : ℝ) : ‖logPolarPoint s θ‖ = Real.exp s := by
  simp [logPolarPoint, Complex.norm_exp]

theorem logPolarPoint_ne_zero (s θ : ℝ) : logPolarPoint s θ ≠ 0 := Complex.exp_ne_zero _

theorem logPolarPoint_log_norm (s θ : ℝ) : Real.log ‖logPolarPoint s θ‖ = s := by
  rw [logPolarPoint_norm, Real.log_exp]

theorem logPolarPoint_mem (τ : Parameter) {s : ℝ} (hs : s ∈ Ioo (-τ.logLength) 0) (θ : ℝ) :
    logPolarPoint s θ ∈ τ.neck := by
  constructor
  · apply (Real.log_lt_log_iff (norm_pos_iff.mpr τ.nonzero)
      (norm_pos_iff.mpr (logPolarPoint_ne_zero s θ))).mp
    rw [logPolarPoint_log_norm]
    simpa only [Parameter.logLength, neg_neg] using hs.1
  · rw [logPolarPoint_norm]
    exact Real.exp_lt_one_iff.mpr hs.2

/-- The velocity is the actual derivative of the exponential coordinate map
on each straight line in the real log-polar coordinate plane. -/
theorem logPolarPoint_hasDerivAt (s θ u v : ℝ) :
    HasDerivAt (fun t : ℝ => logPolarPoint (s + t * u) (θ + t * v))
      (logPolarPoint s θ * ((u : ℂ) + (v : ℂ) * Complex.I)) 0 := by
  have h := (((hasDerivAt_const (0 : ℝ) s).add
    ((hasDerivAt_id (0 : ℝ)).mul_const u)).ofReal_comp).add
      ((((hasDerivAt_const (0 : ℝ) θ).add
        ((hasDerivAt_id (0 : ℝ)).mul_const v)).ofReal_comp).mul_const Complex.I)
  simpa [logPolarPoint] using h.cexp

theorem logPolarPoint_central (τ : Parameter) {s : ℝ} (hs : s ∈ centralBand τ) (θ : ℝ) :
    ‖logPolarPoint s θ‖ < (1 / 4 : ℝ) ∧
      ‖neckSwap τ (logPolarPoint s θ)‖ < (1 / 4 : ℝ) := by
  have hlog : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = ((2 : ℝ) ^ 2)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
    ring
  constructor
  · apply (Real.log_lt_log_iff (norm_pos_iff.mpr (logPolarPoint_ne_zero s θ))
      (by norm_num : (0 : ℝ) < 1 / 4)).mp
    rw [logPolarPoint_log_norm, hlog]
    exact hs.2
  · have hz0 : neckSwap τ (logPolarPoint s θ) ≠ 0 :=
      div_ne_zero τ.nonzero (logPolarPoint_ne_zero s θ)
    apply (Real.log_lt_log_iff (norm_pos_iff.mpr hz0)
      (by norm_num : (0 : ℝ) < 1 / 4)).mp
    rw [neckSwap_log τ (logPolarPoint_ne_zero s θ), logPolarPoint_log_norm, hlog]
    linarith [hs.1]

/-- Pullback of the actual annular tensor to the exact hyperbolic collar
metric on the open central band. The velocity comes from the preceding
actual derivative calculation. -/
theorem neckDensity_logPolar_pullback (τ : Parameter) (A₁ A₂ : ℂ → ℝ)
    {s : ℝ} (hs : s ∈ centralBand τ) (θ u v : ℝ) :
    neckDensity τ A₁ A₂ (logPolarPoint s θ) *
      ‖logPolarPoint s θ * ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
        Collar.lam (Real.pi / τ.logLength) s ^ 2 * (u ^ 2 + v ^ 2) := by
  have hc := logPolarPoint_central τ hs θ
  rw [neckDensity_central τ A₁ A₂ (logPolarPoint_mem τ (centralBand_subset_strip τ hs) θ)
    hc.1.le hc.2.le, neckModelDensity, logPolarPoint_log_norm, norm_mul, mul_pow]
  have hv : ‖(u : ℂ) + (v : ℂ) * Complex.I‖ ^ 2 = u ^ 2 + v ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
    ring
  rw [hv, modelDensity]
  field_simp [norm_ne_zero_iff.mpr (logPolarPoint_ne_zero s θ)]

/-- In Fermi coordinates the grafted metric is exactly the curvature -1
cylinder metric on the part mapping into the central band. -/
theorem neckDensity_fermi_pullback (τ : Parameter) (A₁ A₂ : ℂ → ℝ)
    {r : ℝ} (hr : Cylinder.collarCoordinate (Real.pi / τ.logLength) r ∈ centralBand τ)
    (θ u v : ℝ) :
    neckDensity τ A₁ A₂
        (logPolarPoint (Cylinder.collarCoordinate (Real.pi / τ.logLength) r) (2 * Real.pi * θ)) *
      ‖logPolarPoint (Cylinder.collarCoordinate (Real.pi / τ.logLength) r) (2 * Real.pi * θ) *
        (((deriv (Cylinder.collarCoordinate (Real.pi / τ.logLength)) r * u : ℝ) : ℂ) +
          ((2 * Real.pi * v : ℝ) : ℂ) * Complex.I)‖ ^ 2 =
      u ^ 2 + Cylinder.warp (2 * Real.pi * (Real.pi / τ.logLength)) r ^ 2 * v ^ 2 := by
  rw [neckDensity_logPolar_pullback τ A₁ A₂ hr]
  exact Cylinder.collar_metric_fermi (div_pos Real.pi_pos τ.logLength_pos).ne' r u v

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X]

/-- The same exact hyperbolic pullback holds for the actual global metric
coefficient of the compact plumbing fiber, for every fixed background. -/
theorem graftedMetric_logPolar_pullback (B : BaseCharts X) (τ : Parameter)
    (hfirst : B.first ∈ complexGroupoid.maximalAtlas X)
    (hsecond : B.second ∈ complexGroupoid.maximalAtlas X)
    (A : AtlasMetric (baseMetricChart (X := X))) {s : ℝ} (hs : s ∈ centralBand τ) (θ u v : ℝ) :
    (graftedMetric B τ hfirst hsecond A).weight (Sum.inr ()) (logPolarPoint s θ) *
      ‖logPolarPoint s θ * ((u : ℂ) + (v : ℂ) * Complex.I)‖ ^ 2 =
        Collar.lam (Real.pi / τ.logLength) s ^ 2 * (u ^ 2 + v ^ 2) :=
  neckDensity_logPolar_pullback τ _ _ hs θ u v

end ArithCoh.Jorgenson.Degeneration.Plumbing
