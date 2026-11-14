module
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinAnalyticAtlas
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinDependentSections
public import RequestProject.Jorgenson.Surface.AtlasPort.OpenLineDescent

/-! Smooth coefficient data from the original global analytic stack produce
point coefficients with their genuine spin compatibility and local continuity.
No section comparison is supplied. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Surface Conformal
open ArithCoh.Archimedean.AtlasPort
variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
variable {S : FiniteHolAtlas M} (P : SpinAtlas S)
variable (f : complexFibreOpenSmoothLineZeroSubmodule (spinLineAtlas P) ⊤)

def spinSmoothCoefficientExtension (i : S.ι) : ℂ → ℂ :=
  (f.property.1 i).choose

theorem spinSmoothCoefficientExtension_smooth (i : S.ι) :
    ContDiffOn ℝ ∞ (spinSmoothCoefficientExtension P f i) (S.chart i).target := by
  have hh := (f.property.1 i).choose_spec.1
  simpa only [complexFibreOpenLineFrameChart_target,Opens.coe_top,Set.preimage_univ,Set.inter_univ,
    spinSmoothCoefficientExtension,complexFibreLineFrameChart,spinLineAtlas] using hh

def spinSmoothPointCoefficient (i : S.ι) (p : M) : ℂ :=
  spinSmoothCoefficientExtension P f i ((S.chart i) p)

theorem spinSmoothPointCoefficient_continuousOn (i : S.ι) :
    ContinuousOn (spinSmoothPointCoefficient P f i) (S.chart i).source :=
  (spinSmoothCoefficientExtension_smooth P f i).continuousOn.comp (S.chart i).continuousOn
    (fun p hp => (S.chart i).map_source hp)

theorem spinSmoothPointCoefficient_comp (i j : S.ι) (p : M)
    (hp : p ∈ (S.chart i).source ∩ (S.chart j).source) :
    spinSmoothPointCoefficient P f j p = P.change i j p * spinSmoothPointCoefficient P f i p := by
  let C := complexFibreOpenLineFrameChart (spinLineAtlas P) ⊤
  have hpi : p ∈ (C i).source := ⟨hp.1,Set.mem_univ p⟩
  have hpj : p ∈ (C j).source := ⟨hp.2,Set.mem_univ p⟩
  have hz : (S.chart j) p ∈ ((C j).symm.trans (C i)).source := by
    refine ⟨(C j).map_source hpj,?_⟩
    change (C j).symm ((C j) p) ∈ (C i).source
    rw [(C j).left_inv hpj]
    exact hpi
  have hv : ((C j).symm.trans (C i)) ((S.chart j) p) = (S.chart i) p := by
    change (C i) ((C j).symm ((C j) p)) = _
    rw [(C j).left_inv hpj]
    rfl
  have hz0 : (S.chart j) p ∈ (transition S.chart j i).source := by
    refine ⟨(S.chart j).map_source hp.2,?_⟩
    change (S.chart j).symm ((S.chart j) p) ∈ (S.chart i).source
    rw [(S.chart j).left_inv hp.2]
    exact hp.1
  have hcoeff : spinLineCoeff P j i ((S.chart j) p) = P.change i j p := by
    rw [spinLineCoeff_of_mem P j i hz0,(S.chart j).left_inv hp.2]
  have hh := f.property.2 j i ((S.chart j) p) hz
  have hj := (f.property.1 j).choose_spec.2 ⟨(S.chart j) p,hz.1⟩
  have hi := (f.property.1 i).choose_spec.2
    ⟨((C j).symm.trans (C i)) ((S.chart j) p),(C i).map_source hz.2⟩
  change spinSmoothCoefficientExtension P f j ((S.chart j) p) = _ at hj
  change spinSmoothCoefficientExtension P f i (((C j).symm.trans (C i)) ((S.chart j) p)) = _ at hi
  change spinSmoothCoefficientExtension P f j ((S.chart j) p) =
    P.change i j p * spinSmoothCoefficientExtension P f i ((S.chart i) p)
  rw [hj,hh]
  change spinLineCoeff P j i ((S.chart j) p) * _ = _
  rw [hcoeff,← hi,hv]

/-- The same smooth coefficient data as a genuine dependent bundle section;
the generic constructor fixes its atlas and model-fibre types before actual
plumbing data are substituted. -/
def spinSmoothDependentSection (C : VectorBundleCore ℂ M ℂ S.ι) : ∀ p, C.Fiber p :=
  spinDependentSection (S := S) C (spinSmoothPointCoefficient P f)

end ArithCoh.Jorgenson.Degeneration.SpinGeometry
