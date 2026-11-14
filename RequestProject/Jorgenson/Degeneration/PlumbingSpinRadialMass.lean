module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinCentralMass
public import RequestProject.Jorgenson.Degeneration.SpinAnnulusRadialMass
public import RequestProject.Jorgenson.Degeneration.SpinFermiMassSubstitution
public import RequestProject.Jorgenson.Degeneration.SpinCentralAnnulusTests
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinNeckModes

/-! Genuine compactly supported chart sections on the SAME plumbing spin
bundle, with exact native coordinates and original global dbar domain/action.
This supplies actual supported sections for the collar comparison. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace MeasureTheory
open scoped ContDiff Distributions
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)

variable (n : ℤ) (v : 𝓓(Spin.centralLogStrip τ,ℂ))
local notation "L" => plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "u" => Spin.annulusModeTest τ n (Spin.centralProfile τ v)
local notation "f" => plumbingSpinNeckModeSection B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)
variable (A : AtlasMetric (baseMetricChart (X := X)))
include B τ S P e₁ e₂ he₁ he₂ hcharts n v A

/-- The SAME original global surface L2 norm equals the radial Lebesgue mass,
with the genuine angular period 2π. All supports and coordinate changes are produced. -/
theorem plumbingSpinCentralMode_radial_norm_sq :
    ‖complexFibreLineL2Embedding L
      (plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts)
      (plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A)
      (plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A) f‖ ^ 2 =
      2 * Real.pi * ∫ r, ‖Spin.complexRadialPullback (Real.pi / τ.logLength) v r‖ ^ 2 := by
  rw [plumbingSpinCentralMode_norm_sq]
  have ht : (differentialChart B τ S (.inr ())).target = (τ.neck : Set ℂ) := by
    exact plumbingSpinNeckTarget B τ S P e₁ e₂ he₁ he₂ hcharts
  rw [ht]
  have hzero (z : ℂ) (hz : z ∉ τ.neck) :
      neckModelDensity τ z * (Spin.neckFrameMetric τ z * Complex.normSq (u z)) = 0 := by
    have hu : u z = 0 := image_eq_zero_of_notMem_tsupport (fun hh => hz ((u).tsupport_subset hh))
    simp [hu]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  rw [Spin.annulusModeTest_model_integral,Spin.complexLogRadiusMass_integral]
  have hlen : -Real.pi / (Real.pi / τ.logLength) = -τ.logLength := by field_simp
  have hs :
      (∫ s, Collar.lam (Real.pi / τ.logLength) s * ‖(Spin.centralProfile τ v) s‖ ^ 2) =
      ∫ s in Ioo (-Real.pi / (Real.pi / τ.logLength)) 0,
        Collar.lam (Real.pi / τ.logLength) s * ‖(Spin.centralProfile τ v) s‖ ^ 2 := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    rw [hlen] at hs
    have hv : (Spin.centralProfile τ v) s = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hh => hs ((Spin.centralProfile τ v).tsupport_subset hh))
    simp [hv]
  rw [hs,Spin.complexFermiMass_integral (div_pos Real.pi_pos τ.logLength_pos)]
  rfl

end ArithCoh.Jorgenson.Degeneration.Plumbing
