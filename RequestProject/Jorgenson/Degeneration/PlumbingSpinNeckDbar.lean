module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinNeckModes
public import RequestProject.Jorgenson.Degeneration.SpinLogDbarPullback
public import RequestProject.Jorgenson.Degeneration.SpinAnnulusTests
public import RequestProject.Jorgenson.Surface.AtlasPort.GlobalChartTestCoefficients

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

theorem plumbingSpinNeckMode_dbar_coefficient (z : ℂ) :
    complexFibreOriginalLineDbarCoefficient L f (Sum.inr ()) z =
      localDbar (Spin.annulusModeTest τ n v) z := by
  change complexFibreOriginalLineDbarCoefficient L
    (complexFibreGlobalChartTestSection L (Sum.inr ())
      (plumbingSpinNeckModeTest B τ S P e₁ e₂ he₁ he₂ hcharts n v)) (Sum.inr ()) z = _
  rw [complexFibreOriginalLineDbarCoefficient_globalChartTest_self,chartDbar_apply]
  rfl

theorem plumbingSpinNeckMode_dbar_pullback (w : ℂ) :
    Spin.logHalfFrame w * complexFibreOriginalLineDbarCoefficient L f (Sum.inr ()) (Complex.exp w) *
      star (Complex.exp w) = localDbar (Spin.complexModeCoefficient n v) w := by
  rw [plumbingSpinNeckMode_dbar_coefficient B τ S P e₁ e₂ he₁ he₂ hcharts n v]
  have hc := Spin.logCoefficient_localDbar (Spin.annulusModeTest τ n v) w
    ((Spin.annulusModeTest τ n v).contDiff.differentiable (by simp) (Complex.exp w))
  have hh : Spin.logCoefficient (Spin.annulusModeTest τ n v) = Spin.complexModeCoefficient n v := by
    funext z
    exact Spin.annulusModeTest_logPullback τ n v z
  rw [hh] at hc
  exact hc.symm

theorem plumbingSpinNeckMode_dbar_firstOrder (w : ℂ) :
    Spin.logHalfFrame w * complexFibreOriginalLineDbarCoefficient L f (Sum.inr ()) (Complex.exp w) *
      star (Complex.exp w) =
      (deriv (v : ℝ → ℂ) w.re - (((n : ℝ)+1/2 : ℝ) : ℂ) * v w.re) / 2 *
        Cylinder.angularMode n (1/2) (w.im / (2*Real.pi)) := by
  rw [plumbingSpinNeckMode_dbar_pullback B τ S P e₁ e₂ he₁ he₂ hcharts n v]
  exact Spin.localDbar_complexModeCoefficient n v w (deriv (v : ℝ → ℂ) w.re)
    ((v.contDiff.differentiable (by simp) w.re).hasDerivAt)

theorem plumbingSpinNeckMode_dbar_norm (w : ℂ) :
    4 * ‖Spin.logHalfFrame w * complexFibreOriginalLineDbarCoefficient L f (Sum.inr ()) (Complex.exp w) *
      star (Complex.exp w)‖ ^ 2 =
      ‖deriv (v : ℝ → ℂ) w.re - (((n : ℝ)+1/2 : ℝ) : ℂ) * v w.re‖ ^ 2 := by
  rw [plumbingSpinNeckMode_dbar_pullback B τ S P e₁ e₂ he₁ he₂ hcharts n v]
  exact Spin.localDbar_complexMode_norm n v w (deriv (v : ℝ → ℂ) w.re)
    ((v.contDiff.differentiable (by simp) w.re).hasDerivAt)

variable (A : AtlasMetric (baseMetricChart (X := X)))
local notation "Q" => plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A

theorem plumbingSpinNeckMode_onSmooth :
    plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A
      ⟨complexFibreLineL2Embedding L Q G H f,
        plumbingSpinNeckMode_mem_dbarDomain B τ S P e₁ e₂ he₁ he₂ hcharts n v A⟩ =
      complexFibreLineL2SmoothDbar L Q H G f :=
  plumbingSpinDbar_onSmooth B τ S P e₁ e₂ he₁ he₂ hcharts A f

end ArithCoh.Jorgenson.Degeneration.Plumbing
