module
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedLineEnergy

/-! The actual original global dbar energy divided by the original surface
area density is a continuous, chart-independent nonnegative scalar on the
surface. Both transformation laws are the original constructed laws. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace Filter
namespace ArithCoh.Jorgenson.Degeneration
open ArithCoh.Archimedean.AtlasPort
variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
variable (L : LineAtlas M) (A : ComplexFibreSmoothAreaDensity L)
  (H : ComplexFibreSmoothLineCoefficientMetric L)
  (f : complexFibreOpenSmoothLineZeroSubmodule L ⊤)
local notation "φ" => complexFibreLineFrameChart L

def lineDbarAreaDensity (i : L.ι) (z : ℂ) : ℝ :=
  complexFibreLineDbarEnergyDensity L H f i z / A.weight i z

theorem lineDbarAreaDensity_transition (i j : L.ι) {z : ℂ}
    (hz : z ∈ ((φ i).symm.trans (φ j)).source) :
    lineDbarAreaDensity L A H f i z =
      lineDbarAreaDensity L A H f j (((φ i).symm.trans (φ j)) z) := by
  have hi := A.positive i z hz.1
  have hj := A.positive j _ ((φ j).map_source hz.2)
  unfold lineDbarAreaDensity
  apply (div_eq_div_iff hi.ne' hj.ne').mpr
  rw [complexFibreLineDbarEnergyDensity_transition L H f i j hz,A.transition i j z hz]
  simp only [OpenPartialHomeomorph.trans_apply,OpenPartialHomeomorph.symm_symm]
  ring

def surfaceDbarAreaEnergy (p : M) : ℝ :=
  lineDbarAreaDensity L A H f (L.cover p).choose ((φ (L.cover p).choose) p)

theorem surfaceDbarAreaEnergy_chart (i : L.ι) (p : M) (hp : p ∈ (φ i).source) :
    surfaceDbarAreaEnergy L A H f p = lineDbarAreaDensity L A H f i ((φ i) p) := by
  let j := (L.cover p).choose
  have hj : p ∈ (φ j).source := (L.cover p).choose_spec
  have ht : (φ j).symm ((φ j) p) = p := (φ j).left_inv hj
  have hov : (φ j p) ∈ ((φ j).symm.trans (φ i)).source := by
    refine ⟨(φ j).map_source hj,?_⟩
    change (φ j).symm ((φ j) p) ∈ (φ i).source
    rw [ht]
    exact hp
  have he := lineDbarAreaDensity_transition L A H f j i hov
  change lineDbarAreaDensity L A H f j ((φ j) p) = _
  rw [he]
  congr 1
  change (φ i) ((φ j).symm ((φ j) p)) = (φ i) p
  rw [ht]

theorem surfaceDbarAreaEnergy_nonneg (p : M) : 0 ≤ surfaceDbarAreaEnergy L A H f p := by
  obtain ⟨i,hi⟩ := L.cover p
  rw [surfaceDbarAreaEnergy_chart L A H f i p hi]
  unfold lineDbarAreaDensity complexFibreLineDbarEnergyDensity
  exact div_nonneg (mul_nonneg (H.positive i _ ((φ i).map_source hi)).le
    (Complex.normSq_nonneg _)) (A.positive i _ ((φ i).map_source hi)).le

theorem surfaceDbarAreaEnergy_continuous : Continuous (surfaceDbarAreaEnergy L A H f) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨i,hi⟩ := L.cover p
  have hq : ContinuousOn (lineDbarAreaDensity L A H f i) (φ i).target :=
    (complexFibreLineDbarEnergyDensity_continuousOn L H f i).div
      (A.smooth i).continuousOn (fun z hz => (A.positive i z hz).ne')
  have hc := (hq.comp (φ i).continuousOn (fun q hq => (φ i).map_source hq)).continuousAt
    ((φ i).open_source.mem_nhds hi)
  apply hc.congr_of_eventuallyEq
  filter_upwards [(φ i).open_source.mem_nhds hi] with q hq
  exact surfaceDbarAreaEnergy_chart L A H f i q hq

end ArithCoh.Jorgenson.Degeneration
