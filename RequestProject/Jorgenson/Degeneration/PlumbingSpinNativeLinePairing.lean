module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinIntegratedNorm
public import RequestProject.Jorgenson.Degeneration.SurfaceDbarAreaPairing
public import RequestProject.Jorgenson.Degeneration.IntegralComplexPolarization
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinDolbeault

/-! The original spin coefficient Hilbert norm is EXACTLY the integral of
the independently constructed genuine bundle section norm against the SAME
original grafted area. Integrability is proved from actual partition pieces;
it is not inferred from a potentially undefined Bochner integral. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
local instance linePairingMeasurable (B : BaseCharts X) (τ : Parameter) : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance linePairingBorel (B : BaseCharts X) (τ : Parameter) : BorelSpace (Fiber B τ) := ⟨rfl⟩
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))
variable (f : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
local notation "L" => plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "Q" => plumbingSpinAnalyticPartition B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "G" => plumbingSpinAnalyticArea B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "H" => plumbingSpinAnalyticMetric B τ S P e₁ e₂ he₁ he₂ hcharts A
local notation "E" => surfaceDbarAreaEnergy L G H f
local notation "μ" => graftedArea B τ
  (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₁) (hcharts e₁))
  (Eq.mp (congrArg (fun c => c ∈ complexGroupoid.maximalAtlas X) he₂) (hcharts e₂)) A
include A f

variable (g : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)

def plumbingSpinNativeLinePairing : Fiber B τ → ℂ :=
  polarizedRealEnergy (fun h => plumbingSpinSectionEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A h) f g

theorem plumbingSpinNativeLinePairing_integrable :
    Integrable (plumbingSpinNativeLinePairing B τ S P e₁ e₂ he₁ he₂ hcharts A f g) μ :=
  polarizedRealEnergy_integrable μ
    (fun h => plumbingSpinSectionEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A h)
    (fun h => plumbingSpinSectionEnergy_integrable B τ S P e₁ e₂ he₁ he₂ hcharts A h) f g

theorem plumbingSpinNativeLinePairing_integral :
    (∫ p, plumbingSpinNativeLinePairing B τ S P e₁ e₂ he₁ he₂ hcharts A f g p ∂μ) =
      ⟪complexFibreLineL2Embedding L Q G H f,complexFibreLineL2Embedding L Q G H g⟫_ℂ :=
  polarizedRealEnergy_integral μ
    (fun h => plumbingSpinSectionEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A h)
    (fun h => plumbingSpinSectionEnergy_integrable B τ S P e₁ e₂ he₁ he₂ hcharts A h)
    (complexFibreLineL2Embedding L Q G H).toLinearMap
    (fun h => (plumbingSpinL2Embedding_native_norm_sq B τ S P e₁ e₂ he₁ he₂ hcharts A h).symm) f g

theorem plumbingSpinNativeLinePairing_chart (i : S.ι ⊕ Unit) (p : Fiber B τ)
    (hp : p ∈ (differentialChart B τ S i).source) :
    plumbingSpinNativeLinePairing B τ S P e₁ e₂ he₁ he₂ hcharts A f g p =
      ((H).weight i (differentialChart B τ S i p) : ℂ) *
        (star (complexFibreOriginalLineCoefficient L f i (differentialChart B τ S i p)) *
          complexFibreOriginalLineCoefficient L g i (differentialChart B τ S i p)) := by
  let z := differentialChart B τ S i p
  let w := (H).weight i z
  have he (h : complexFibreOpenSmoothLineZeroSubmodule L ⊤) :
      plumbingSpinSectionEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A h p =
        w * Complex.normSq (originalLineCoefficientLinear L i z h) := by
    have hh := plumbingSpinSectionEnergy_original_chart B τ S P e₁ e₂ he₁ he₂ hcharts A h i z
      ((differentialChart B τ S i).map_source hp)
    rw [(differentialChart B τ S i).left_inv hp] at hh
    exact hh
  unfold plumbingSpinNativeLinePairing polarizedRealEnergy
  dsimp only
  rw [he (f+g),he (f-g),he (f-Complex.I • g),he (f+Complex.I • g)]
  simp only [map_add,map_sub,map_smul,smul_eq_mul]
  exact weightedComplexPolarization w (originalLineCoefficientLinear L i z f) (originalLineCoefficientLinear L i z g)

theorem plumbingSpinNativeLinePairing_continuous :
    Continuous (plumbingSpinNativeLinePairing B τ S P e₁ e₂ he₁ he₂ hcharts A f g) := by
  have h1 := (plumbingSpinSectionEnergy_continuous B τ S P e₁ e₂ he₁ he₂ hcharts A (f+g)).sub
    (plumbingSpinSectionEnergy_continuous B τ S P e₁ e₂ he₁ he₂ hcharts A (f-g))
  have h2 := (plumbingSpinSectionEnergy_continuous B τ S P e₁ e₂ he₁ he₂ hcharts A (f-Complex.I • g)).sub
    (plumbingSpinSectionEnergy_continuous B τ S P e₁ e₂ he₁ he₂ hcharts A (f+Complex.I • g))
  exact ((Complex.continuous_ofReal.comp h1).add
    ((Complex.continuous_ofReal.comp h2).mul continuous_const)).div_const 4

theorem plumbingSpinNativeLinePairing_norm_sq (p : Fiber B τ) :
    ‖plumbingSpinNativeLinePairing B τ S P e₁ e₂ he₁ he₂ hcharts A f g p‖ ^ 2 =
      plumbingSpinSectionEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A f p *
        plumbingSpinSectionEnergy B τ S P e₁ e₂ he₁ he₂ hcharts A g p := by
  obtain ⟨i,hi⟩ := (L).cover p
  let z := differentialChart B τ S i p
  have hz := (differentialChart B τ S i).map_source hi
  have hf := plumbingSpinSectionEnergy_original_chart B τ S P e₁ e₂ he₁ he₂ hcharts A f i z hz
  have hg := plumbingSpinSectionEnergy_original_chart B τ S P e₁ e₂ he₁ he₂ hcharts A g i z hz
  rw [(differentialChart B τ S i).left_inv hi] at hf hg
  rw [plumbingSpinNativeLinePairing_chart B τ S P e₁ e₂ he₁ he₂ hcharts A f g i p hi,hf,hg]
  change ‖((H).weight i z : ℂ) *
      (star (complexFibreOriginalLineCoefficient L f i z) * complexFibreOriginalLineCoefficient L g i z)‖ ^ 2 =
    ((H).weight i z * Complex.normSq (complexFibreOriginalLineCoefficient L f i z)) *
      ((H).weight i z * Complex.normSq (complexFibreOriginalLineCoefficient L g i z))
  simp only [norm_mul,mul_pow,norm_star,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.normSq_eq_norm_sq]
  ring

end ArithCoh.Jorgenson.Degeneration.Plumbing
