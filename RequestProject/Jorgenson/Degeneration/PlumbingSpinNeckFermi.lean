module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinNeckDbar
public import RequestProject.Jorgenson.Degeneration.SpinLogDbarPullback
public import RequestProject.Jorgenson.Degeneration.SpinAnnulusTests
public import RequestProject.Jorgenson.Degeneration.SpinComplexRadialPullback

/-! Genuine compactly supported chart sections on the SAME plumbing spin
bundle, with exact native coordinates and original global dbar domain/action.
This supplies actual supported sections for the collar comparison. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)

variable (n : ℤ) (v : 𝓓(Spin.annulusLogStrip τ,ℂ))
local notation "L" => plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "f" => plumbingSpinNeckModeSection B τ S P e₁ e₂ he₁ he₂ hcharts n v
include B τ S P e₁ e₂ he₁ he₂ hcharts n v

variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "M" => plumbingSpinFrameMetric B τ S hcharts (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁)) (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A

/-- Genuine central-neck coefficient energy with BOTH actual coordinate Jacobians. -/
theorem plumbingSpinNeckMode_central_energy (r φ : ℝ)
    (hz : Complex.exp ((Spin.orientedCoordinate (Real.pi / τ.logLength) r : ℂ) + (φ : ℂ)*Complex.I) ∈ τ.neck)
    (h₁ : ‖Complex.exp ((Spin.orientedCoordinate (Real.pi / τ.logLength) r : ℂ) + (φ : ℂ)*Complex.I)‖ ≤ (1/4 : ℝ))
    (h₂ : ‖neckSwap τ (Complex.exp ((Spin.orientedCoordinate (Real.pi / τ.logLength) r : ℂ) + (φ : ℂ)*Complex.I))‖ ≤ (1/4 : ℝ)) :
    let w : ℂ := (Spin.orientedCoordinate (Real.pi / τ.logLength) r : ℂ) + (φ : ℂ)*Complex.I
    (4 * M (.inr ()) (Complex.exp w) *
      ‖complexFibreOriginalLineDbarCoefficient L f (.inr ()) (Complex.exp w)‖ ^ 2 *
      ‖Complex.exp w‖ ^ 2) * deriv (Spin.orientedCoordinate (Real.pi / τ.logLength)) r =
      ‖deriv (Spin.complexRadialPullback (Real.pi / τ.logLength) v) r -
        (Cylinder.frequency n (1/2) / Cylinder.warp (2*Real.pi*(Real.pi / τ.logLength)) r : ℂ) *
          Spin.complexRadialPullback (Real.pi / τ.logLength) v r‖ ^ 2 := by
  dsimp only
  let w : ℂ := (Spin.orientedCoordinate (Real.pi / τ.logLength) r : ℂ) + (φ : ℂ)*Complex.I
  have hc := plumbingSpinNeckMode_dbar_pullback B τ S P e₁ e₂ he₁ he₂ hcharts n v w
  have hn := congrArg (fun z : ℂ => ‖z‖ ^ 2) hc
  simp only [norm_mul,mul_pow,norm_star,Spin.logHalfFrame_norm_square] at hn
  rw [plumbingSpinFrameMetric_central_model B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A hz h₁ h₂]
  have hl : Real.log ‖Complex.exp w‖ = Spin.orientedCoordinate (Real.pi / τ.logLength) r := by
    simp [w,Complex.norm_exp]
  have he :
      (4 * Spin.neckFrameMetric τ (Complex.exp w) *
        ‖complexFibreOriginalLineDbarCoefficient L f (.inr ()) (Complex.exp w)‖ ^ 2 * ‖Complex.exp w‖ ^ 2) *
        deriv (Spin.orientedCoordinate (Real.pi / τ.logLength)) r =
      Spin.complexFermiSpinEnergy (Real.pi / τ.logLength) n v r φ := by
    unfold Spin.neckFrameMetric
    rw [hl]
    unfold Spin.complexFermiSpinEnergy
    rw [← hn]
    ring
  exact he.trans (Spin.complexFermiSpinEnergy_factor
    (div_pos Real.pi_pos τ.logLength_pos) n v r φ
    (deriv (v : ℝ → ℂ) (Spin.orientedCoordinate (Real.pi / τ.logLength) r))
    ((v.contDiff.differentiable (by simp) _).hasDerivAt))

/-- Genuine original spin mass with the grafted surface density and both Jacobians. -/
theorem plumbingSpinNeckMode_central_mass (r φ : ℝ)
    (hz : Complex.exp ((Spin.orientedCoordinate (Real.pi / τ.logLength) r : ℂ) + (φ : ℂ)*Complex.I) ∈ τ.neck)
    (h₁ : ‖Complex.exp ((Spin.orientedCoordinate (Real.pi / τ.logLength) r : ℂ) + (φ : ℂ)*Complex.I)‖ ≤ (1/4 : ℝ))
    (h₂ : ‖neckSwap τ (Complex.exp ((Spin.orientedCoordinate (Real.pi / τ.logLength) r : ℂ) + (φ : ℂ)*Complex.I))‖ ≤ (1/4 : ℝ)) :
    let w : ℂ := (Spin.orientedCoordinate (Real.pi / τ.logLength) r : ℂ) + (φ : ℂ)*Complex.I
    ((plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A).weight (.inr ()) (Complex.exp w) *
      (M (.inr ()) (Complex.exp w) *
        ‖complexFibreOriginalLineCoefficient L f (.inr ()) (Complex.exp w)‖ ^ 2) *
      ‖Complex.exp w‖ ^ 2) * deriv (Spin.orientedCoordinate (Real.pi / τ.logLength)) r =
      ‖Spin.complexRadialPullback (Real.pi / τ.logLength) v r‖ ^ 2 := by
  dsimp only
  let w : ℂ := (Spin.orientedCoordinate (Real.pi / τ.logLength) r : ℂ) + (φ : ℂ)*Complex.I
  have hm := Spin.logCoefficient_metric τ
    (complexFibreOriginalLineCoefficient L f (.inr ())) w
  rw [plumbingSpinNeckMode_logPullback B τ S P e₁ e₂ he₁ he₂ hcharts n v] at hm
  have hl : Real.log ‖Complex.exp w‖ = Spin.orientedCoordinate (Real.pi / τ.logLength) r := by
    simp [w,Complex.norm_exp]
  have hd : neckModelDensity τ (Complex.exp w) * ‖Complex.exp w‖ ^ 2 =
      Collar.lam (Real.pi / τ.logLength) (Spin.orientedCoordinate (Real.pi / τ.logLength) r) ^ 2 := by
    unfold neckModelDensity modelDensity
    rw [hl]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (Complex.exp_ne_zero w)))
  rw [plumbingSpinAtlasMetric_neck_weight B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A hz,
    neckDensity_central τ _ _ hz h₁ h₂,
    plumbingSpinFrameMetric_central_model B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A hz h₁ h₂]
  rw [← hm]
  calc
    _ = (Spin.logFrameMetric (Real.pi / τ.logLength) (Spin.orientedCoordinate (Real.pi / τ.logLength) r) *
        (neckModelDensity τ (Complex.exp w) * ‖Complex.exp w‖ ^ 2) *
        ‖Spin.complexModeCoefficient n v w‖ ^ 2) *
        deriv (Spin.orientedCoordinate (Real.pi / τ.logLength)) r := by
      simp only [w,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero]
      ring
    _ = _ := by
      rw [hd]
      exact Spin.complexFermiSpinMass (div_pos Real.pi_pos τ.logLength_pos) n v r φ

end ArithCoh.Jorgenson.Degeneration.Plumbing
