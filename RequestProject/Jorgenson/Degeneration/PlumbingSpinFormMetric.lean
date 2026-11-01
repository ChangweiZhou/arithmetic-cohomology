module
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinDbarNativeNorm
public import RequestProject.Jorgenson.Degeneration.ConformalAntiholomorphicFormMetric
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinDolbeault

/-! The original spin coefficient Hilbert norm is EXACTLY the integral of
the independently constructed genuine bundle section norm against the SAME
original grafted area. Integrability is proved from actual partition pieces;
it is not inferred from a potentially undefined Bochner integral. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace MeasureTheory
open scoped ContDiff ENNReal
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
local instance formMetricMeasurable (B : BaseCharts X) (τ : Parameter) : MeasurableSpace (Fiber B τ) := borel (Fiber B τ)
local instance formMetricBorel (B : BaseCharts X) (τ : Parameter) : BorelSpace (Fiber B τ) := ⟨rfl⟩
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

def plumbingSpinDbarPointFormNormSq (p : Fiber B τ) : ℝ :=
  let i := ((L).cover p).choose
  let z := differentialChart B τ S i p
  Conformal.formMetricNormSq
    (plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A |>.weight i z)
    ((H).weight i z) (ArithCoh.Archimedean.form01 (complexFibreOriginalLineDbarCoefficient L f i z))

theorem plumbingSpinDbarPointFormNormSq_eq (p : Fiber B τ) :
    plumbingSpinDbarPointFormNormSq B τ S P e₁ e₂ he₁ he₂ hcharts A f p = 2 * E p := by
  let i := ((L).cover p).choose
  have hi : p ∈ (differentialChart B τ S i).source := ((L).cover p).choose_spec
  have hz := (differentialChart B τ S i).map_source hi
  unfold plumbingSpinDbarPointFormNormSq
  dsimp only
  rw [Conformal.form01_metricNormSq
    ((plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A).positive i _ hz)]
  rw [surfaceDbarAreaEnergy_chart L G H f i p hi]
  unfold lineDbarAreaDensity complexFibreLineDbarEnergyDensity
  rw [Complex.normSq_eq_norm_sq]
  change 2 * (H).weight i (differentialChart B τ S i p) /
    (G).weight i (differentialChart B τ S i p) *
      ‖complexFibreOriginalLineDbarCoefficient L f i (differentialChart B τ S i p)‖ ^ 2 =
    2 * ((H).weight i (differentialChart B τ S i p) *
      ‖complexFibreOriginalLineDbarCoefficient L f i (differentialChart B τ S i p)‖ ^ 2 /
        (G).weight i (differentialChart B τ S i p))
  ring

theorem plumbingSpinDbarPointFormNormSq_chart (i : S.ι ⊕ Unit) (p : Fiber B τ)
    (hp : p ∈ (differentialChart B τ S i).source) :
    plumbingSpinDbarPointFormNormSq B τ S P e₁ e₂ he₁ he₂ hcharts A f p =
      Conformal.formMetricNormSq
        ((plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A).weight i
          (differentialChart B τ S i p))
        ((H).weight i (differentialChart B τ S i p))
        (ArithCoh.Archimedean.form01 (complexFibreOriginalLineDbarCoefficient L f i (differentialChart B τ S i p))) := by
  have hz := (differentialChart B τ S i).map_source hp
  rw [plumbingSpinDbarPointFormNormSq_eq,Conformal.form01_metricNormSq
    ((plumbingSpinAtlasMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A).positive i _ hz)]
  rw [surfaceDbarAreaEnergy_chart L G H f i p hp]
  unfold lineDbarAreaDensity complexFibreLineDbarEnergyDensity
  rw [Complex.normSq_eq_norm_sq]
  change 2 * ((H).weight i (differentialChart B τ S i p) *
      ‖complexFibreOriginalLineDbarCoefficient L f i (differentialChart B τ S i p)‖ ^ 2 /
        (G).weight i (differentialChart B τ S i p)) =
    2 * (H).weight i (differentialChart B τ S i p) /
      (G).weight i (differentialChart B τ S i p) *
        ‖complexFibreOriginalLineDbarCoefficient L f i (differentialChart B τ S i p)‖ ^ 2
  ring

theorem plumbingSpinDbarPointFormNormSq_continuous :
    Continuous (plumbingSpinDbarPointFormNormSq B τ S P e₁ e₂ he₁ he₂ hcharts A f) := by
  have he : plumbingSpinDbarPointFormNormSq B τ S P e₁ e₂ he₁ he₂ hcharts A f = fun p => 2 * E p :=
    funext (plumbingSpinDbarPointFormNormSq_eq B τ S P e₁ e₂ he₁ he₂ hcharts A f)
  rw [he]
  exact continuous_const.mul (surfaceDbarAreaEnergy_continuous L G H f)

theorem plumbingSpinDbarPointFormNormSq_integrable :
    Integrable (plumbingSpinDbarPointFormNormSq B τ S P e₁ e₂ he₁ he₂ hcharts A f) μ := by
  have he : plumbingSpinDbarPointFormNormSq B τ S P e₁ e₂ he₁ he₂ hcharts A f = fun p => 2 * E p :=
    funext (plumbingSpinDbarPointFormNormSq_eq B τ S P e₁ e₂ he₁ he₂ hcharts A f)
  rw [he]
  exact (plumbingSpinDbarAreaEnergy_integrable B τ S P e₁ e₂ he₁ he₂ hcharts A f).const_mul 2

theorem plumbingSpinDbarPointFormNormSq_integral :
    (∫ p, plumbingSpinDbarPointFormNormSq B τ S P e₁ e₂ he₁ he₂ hcharts A f p ∂μ) =
      2 * ‖plumbingSpinDbar B τ S P e₁ e₂ he₁ he₂ hcharts A
        ⟨complexFibreLineL2Embedding L Q G H f,
          plumbingSpinDbar_smooth_mem_domain B τ S P e₁ e₂ he₁ he₂ hcharts A f⟩‖ ^ 2 := by
  have he : plumbingSpinDbarPointFormNormSq B τ S P e₁ e₂ he₁ he₂ hcharts A f = fun p => 2 * E p :=
    funext (plumbingSpinDbarPointFormNormSq_eq B τ S P e₁ e₂ he₁ he₂ hcharts A f)
  rw [he,integral_const_mul,plumbingSpinDbar_native_norm_sq]

end ArithCoh.Jorgenson.Degeneration.Plumbing
