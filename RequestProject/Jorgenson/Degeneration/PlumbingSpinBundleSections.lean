module
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinSmoothSections
public import RequestProject.Jorgenson.Degeneration.PlumbingSpinAnalyticData

/-! EVERY original smooth analytic spin coefficient section reconstructs a
continuous section of the SAME actual dependent plumbing vector bundle. Its
native trivialization coordinates are exactly the original coefficient data,
and native point norms recover the original intrinsic metric in every chart. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace Bundle
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface SpinGeometry Conformal Differentials
open ArithCoh.Archimedean.AtlasPort
variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (τ : Parameter) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)

/-- SAME original bundle core with its already proved analytic index type
made explicit. The value is literally the original core; no reindexing or
new gluing data is chosen. -/
def plumbingSpinBundleCore_analyticIndex : VectorBundleCore ℂ (Fiber B τ) ℂ
    (plumbingDifferentialAtlas B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)).ι :=
  plumbingSpinBundleCore B τ S P e₁ e₂ he₁ he₂

local notation "C" => plumbingSpinBundleCore_analyticIndex B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "R" => plumbingSpinAtlas B τ S P e₁ e₂ he₁ he₂ hcharts
local notation "L" => plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts

variable (f : complexFibreOpenSmoothLineZeroSubmodule
  (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)

def plumbingSpinBundleSection :=
  spinSmoothDependentSection
    (S := plumbingDifferentialAtlas B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂)) R f C

theorem plumbingSpinBundleSection_continuous :
    Continuous (fun p : Fiber B τ => (⟨p,plumbingSpinBundleSection B τ S P e₁ e₂ he₁ he₂ hcharts f p⟩ : (C).TotalSpace)) :=
  spinDependentSection_continuous R C
    (plumbingSpinBundleCore_baseSet B τ S P e₁ e₂ he₁ he₂)
    (fun i j p _ v => plumbingSpinAtlas_actual_transition B τ S P e₁ e₂ he₁ he₂ hcharts i j p v)
    (spinSmoothPointCoefficient R f) (spinSmoothPointCoefficient_comp R f)
    (spinSmoothPointCoefficient_continuousOn R f)

theorem plumbingSpinBundleSection_localTriv (i : S.ι ⊕ Unit) (p : Fiber B τ)
    (hp : p ∈ (differentialChart B τ S i).source) :
    ((C).localTriv i) ⟨p,plumbingSpinBundleSection B τ S P e₁ e₂ he₁ he₂ hcharts f p⟩ =
      (p,spinSmoothPointCoefficient R f i p) :=
  spinDependentSection_localTriv R C
    (plumbingSpinBundleCore_baseSet B τ S P e₁ e₂ he₁ he₂)
    (fun i j p _ v => plumbingSpinAtlas_actual_transition B τ S P e₁ e₂ he₁ he₂ hcharts i j p v)
    (spinSmoothPointCoefficient R f) (spinSmoothPointCoefficient_comp R f) i p hp

theorem plumbingSpinBundleSection_original_coordinate (i : S.ι ⊕ Unit) (p : Fiber B τ)
    (hp : p ∈ (differentialChart B τ S i).source) :
    (((C).localTriv i) ⟨p,plumbingSpinBundleSection B τ S P e₁ e₂ he₁ he₂ hcharts f p⟩).2 =
      f.val i ⟨differentialChart B τ S i p,⟨(differentialChart B τ S i).map_source hp,trivial⟩⟩ := by
  rw [plumbingSpinBundleSection_localTriv B τ S P e₁ e₂ he₁ he₂ hcharts f i p hp]
  change spinSmoothCoefficientExtension R f i (differentialChart B τ S i p) = _
  exact (f.property.1 i).choose_spec.2
    ⟨differentialChart B τ S i p,⟨(differentialChart B τ S i).map_source hp,trivial⟩⟩

variable (A : AtlasMetric (baseMetricChart (X := X)))

def plumbingSpinBundlePointNormSq (p : Fiber B τ) (v : (C).Fiber p) : ℝ :=
  let i := (C).indexAt p
  plumbingSpinFrameMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A i
    (differentialChart B τ S i p) * ‖(show ℂ from v)‖ ^ 2

theorem plumbingSpinBundlePointNormSq_local (i : S.ι ⊕ Unit) (p : Fiber B τ)
    (hp : p ∈ (differentialChart B τ S i).source) (v : (C).Fiber p) :
    plumbingSpinBundlePointNormSq B τ S P e₁ e₂ he₁ he₂ hcharts A p v =
      plumbingSpinFrameMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A i
        (differentialChart B τ S i p) * ‖(((C).localTriv i) ⟨p,v⟩).2‖ ^ 2 := by
  have hj : p ∈ (differentialChart B τ S ((C).indexAt p)).source := by
    rw [← plumbingSpinBundleCore_baseSet B τ S P e₁ e₂ he₁ he₂]
    exact (C).mem_baseSet_at p
  simpa only [plumbingSpinBundlePointNormSq,VectorBundleCore.localTriv_apply] using
    (plumbingSpinBundle_norm_invariant B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A
    P e₁ e₂ he₁ he₂ ((C).indexAt p) i p ⟨hj,hp⟩ v).symm

theorem plumbingSpinBundleSection_original_pointNorm (i : S.ι ⊕ Unit) (p : Fiber B τ)
    (hp : p ∈ (differentialChart B τ S i).source) :
    plumbingSpinBundlePointNormSq B τ S P e₁ e₂ he₁ he₂ hcharts A p
      (plumbingSpinBundleSection B τ S P e₁ e₂ he₁ he₂ hcharts f p) =
      plumbingSpinFrameMetric B τ S hcharts (he₁ ▸ hcharts e₁) (he₂ ▸ hcharts e₂) A i
        (differentialChart B τ S i p) *
        ‖f.val i ⟨differentialChart B τ S i p,⟨(differentialChart B τ S i).map_source hp,trivial⟩⟩‖ ^ 2 := by
  rw [plumbingSpinBundlePointNormSq_local B τ S P e₁ e₂ he₁ he₂ hcharts A i p hp,
    plumbingSpinBundleSection_original_coordinate B τ S P e₁ e₂ he₁ he₂ hcharts f i p hp]

end ArithCoh.Jorgenson.Degeneration.Plumbing
