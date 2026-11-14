module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinCentralDbarEnergy
public import RequestProject.Jorgenson.Degeneration.SpinFermiDbarEnergySubstitution
public import RequestProject.Jorgenson.Degeneration.SpinAnnulusDbarPolarEnergy
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinRadialMass
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinNeckFermi
public import RequestProject.Jorgenson.Degeneration.SpinRadialTestSobolev

/-! The actual plumbing modes map into the ORIGINAL radial Hilbert space and
closed factor domain, preserving the genuine surface mass normalization. -/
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
local notation "f" => plumbingSpinNeckModeSection B τ S P e₁ e₂ he₁ he₂ hcharts n (Spin.centralProfile τ v)
variable (A : AtlasMetric (baseMetricChart (X := X)))

local notation "Q" => plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "u" => Spin.annulusModeTest τ n (Spin.centralProfile τ v)

theorem plumbingSpinCentralMode_dbar_radial_norm_sq :
    ‖plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A
      ⟨complexFibreLineL2Embedding L Q G H f,
        plumbingSpinDbar_smooth_mem_domain B τ S P e₁ e₂ he₁ he₂ hcharts A f⟩‖ ^ 2 =
      (Real.pi/2) * ‖Spin.testL2
        (Spin.testFactor (2*Real.pi*(Real.pi / τ.logLength)) (Cylinder.frequency n (1/2))
          (ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos) (div_pos Real.pi_pos τ.logLength_pos)))
          (Spin.plumbingRadialTest τ (Spin.centralProfile τ v)))‖ ^ 2 := by
  rw [plumbingSpinCentralMode_dbar_model_norm_sq,Spin.annulusModeTest_dbar_model_integral]
  let q : ℝ → ℝ := fun s =>
    ‖deriv (Spin.centralProfile τ v : ℝ → ℂ) s -
      (((n : ℝ)+1/2 : ℝ) : ℂ) * (Spin.centralProfile τ v) s‖ ^ 2 /
        (4 * Collar.lam (Real.pi / τ.logLength) s)
  have hr :
      (∫ r in Ioi (0 : ℝ),
        ‖deriv (Spin.centralProfile τ v : ℝ → ℂ) (Real.log r) -
          (((n : ℝ)+1/2 : ℝ) : ℂ) * (Spin.centralProfile τ v) (Real.log r)‖ ^ 2 /
          (4 * Collar.lam (Real.pi / τ.logLength) (Real.log r) * r)) = ∫ s, q s := by
    simpa only [q,div_div] using Spin.realLogRadius_integral q
  rw [hr]
  have hs : (∫ s, q s) = ∫ s in Ioo (-τ.logLength) 0, q s := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    have ht : s ∉ tsupport (Spin.centralProfile τ v) :=
      fun hh => hs ((Spin.centralProfile τ v).tsupport_subset hh)
    have hv : (Spin.centralProfile τ v) s = 0 := image_eq_zero_of_notMem_tsupport ht
    have hd : deriv (Spin.centralProfile τ v : ℝ → ℂ) s = 0 :=
      (notMem_tsupport_iff_eventuallyEq.mp ht).deriv_eq.trans (deriv_const s 0)
    simp [q,hv,hd]
  rw [hs]
  change 2 * Real.pi *
    (∫ s in Ioo (-τ.logLength) 0,
      ‖deriv (Spin.centralProfile τ v : ℝ → ℂ) s -
        (((n : ℝ)+1/2 : ℝ) : ℂ) * (Spin.centralProfile τ v) s‖ ^ 2 /
          (4 * Collar.lam (Real.pi / τ.logLength) s)) = _
  rw [Spin.plumbingRadialTest_dbar_energy_integral]
  ring

theorem plumbingSpinCentralMode_dbar_closedFactor_norm_sq :
    ‖plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A
      ⟨complexFibreLineL2Embedding L Q G H f,
        plumbingSpinDbar_smooth_mem_domain B τ S P e₁ e₂ he₁ he₂ hcharts A f⟩‖ ^ 2 =
      (Real.pi/2) * ‖Spin.closedFactor (2*Real.pi*(Real.pi / τ.logLength)) (Cylinder.frequency n (1/2))
        (ne_of_gt (mul_pos (mul_pos (by norm_num) Real.pi_pos) (div_pos Real.pi_pos τ.logLength_pos)))
        ⟨Spin.testL2 (Spin.plumbingRadialTest τ (Spin.centralProfile τ v)),
          Spin.plumbingRadialTest_mem_closedFactor τ (Spin.centralProfile τ v) n⟩‖ ^ 2 := by
  rw [Spin.plumbingRadialTest_closedFactor_action]
  exact plumbingSpinCentralMode_dbar_radial_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts n v A

end ArithCoh.Jorgenson.Degeneration.Plumbing
