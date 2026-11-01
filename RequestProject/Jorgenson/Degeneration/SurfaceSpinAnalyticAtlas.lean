module
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinMetric
public import RequestProject.Jorgenson.Surface.AtlasScalar

/-! The SAME holomorphic spin line, in the existing general line analytic
stack. Its coefficient convention is explicitly reversed from forward vector
coordinate changes. Partition and area/line metrics are produced from the
original atlas and conformal metric, allowing reuse of the actual global
Dolbeault/L2 construction. -/
@[expose] public noncomputable section
open Set Topology TopologicalSpace
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Surface Conformal
open ArithCoh.Archimedean.AtlasPort
variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M}

def spinLineCoeff (P : SpinAtlas S) (i j : S.ι) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ (transition S.chart i j).source then P.change j i ((S.chart i).symm z) else 0

theorem spinLineCoeff_of_mem (P : SpinAtlas S) (i j : S.ι) {z : ℂ}
    (hz : z ∈ (transition S.chart i j).source) :
    spinLineCoeff P i j z = P.change j i ((S.chart i).symm z) := by
  simp only [spinLineCoeff,if_pos hz]

variable [CompactSpace M] [T2Space M]

def spinLineAtlas (P : SpinAtlas S) : LineAtlas M where
  ι := S.ι
  chart := S.chart
  cover := S.cover
  transition_analytic i j := analyticOnNhd_of_mem_complexGroupoid (S.holo i j)
  coeff := spinLineCoeff P
  coeff_zero i j z hz := by simp only [spinLineCoeff,transition,if_neg hz]
  coeff_analytic i j := by
    have hd : DifferentiableOn ℂ (spinLineCoeff P i j) (transition S.chart i j).source :=
      (P.holomorphic j i).congr (fun z hz => spinLineCoeff_of_mem P i j hz)
    exact hd.analyticOnNhd (transition S.chart i j).open_source
  coeff_self i z hz := by
    rw [spinLineCoeff_of_mem P i i ⟨hz,(S.chart i).map_target hz⟩]
    exact P.self i _ ((S.chart i).map_target hz)
  coeff_comp i j k z hij hik := by
    have hpj : (S.chart i).symm z ∈ (S.chart j).source := hij.2
    have he : (S.chart j).symm ((S.chart j) ((S.chart i).symm z)) = (S.chart i).symm z :=
      (S.chart j).left_inv hpj
    have hjk : transition S.chart i j z ∈ (transition S.chart j k).source := by
      refine ⟨(S.chart j).map_source hij.2,?_⟩
      change (S.chart j).symm ((S.chart j) ((S.chart i).symm z)) ∈ (S.chart k).source
      rw [he]
      exact hik
    change spinLineCoeff P i j z * spinLineCoeff P j k (transition S.chart i j z) = spinLineCoeff P i k z
    rw [spinLineCoeff_of_mem P i j hij,spinLineCoeff_of_mem P j k hjk,
      spinLineCoeff_of_mem P i k ⟨hij.1,hik⟩]
    change P.change j i ((S.chart i).symm z) *
      P.change k j ((S.chart j).symm ((S.chart j) ((S.chart i).symm z))) = _
    rw [he]
    exact P.comp k j i _ ⟨⟨hik,hij.2⟩,(S.chart i).map_target hij.1⟩
  compact := inferInstance
  t2 := inferInstance

def spinAnalyticPartition (P : SpinAtlas S) : ComplexFibreFiniteFramePartition (spinLineAtlas P) := by
  let Q := scalarFramePartition S.chart S.cover S.holo
  exact ⟨Q.frames,Q.cover,Q.weight,Q.smooth,Q.nonneg,Q.sum_one,Q.support⟩

def spinAnalyticArea (P : SpinAtlas S) (A : AtlasMetric S.chart) :
    ComplexFibreSmoothAreaDensity (spinLineAtlas P) where
  weight := A.weight
  smooth := A.smooth
  positive := A.positive
  transition i j z hz := A.transform i j z hz

def spinAnalyticMetric (P : SpinAtlas S) (A : AtlasMetric S.chart) :
    ComplexFibreSmoothLineCoefficientMetric (spinLineAtlas P) where
  weight := spinFrameMetric A
  smooth := spinFrameMetric_smooth A
  positive i z hz := spinFrameMetric_positive A i hz
  transition i j z hz := by
    have hzi : z ∈ (S.chart i).target := hz.1
    have hpj : (S.chart i).symm z ∈ (S.chart j).source := hz.2
    have he : (S.chart j).symm ((S.chart j) ((S.chart i).symm z)) = (S.chart i).symm z :=
      (S.chart j).left_inv hpj
    have hp : (S.chart i).symm z ∈ (S.chart i).source ∩ (S.chart j).source :=
      ⟨(S.chart i).map_target hz.1,hz.2⟩
    have hw : transition S.chart i j z ∈ (transition S.chart j i).source := by
      refine ⟨(S.chart j).map_source hz.2,?_⟩
      change (S.chart j).symm ((S.chart j) ((S.chart i).symm z)) ∈ (S.chart i).source
      rw [he]
      exact hp.1
    have hh := spinFrameMetric_transform P A i j ((S.chart i).symm z) hp
    rw [(S.chart i).right_inv hzi] at hh
    change spinFrameMetric A i z = Complex.normSq (spinLineCoeff P j i (transition S.chart i j z)) * _
    rw [spinLineCoeff_of_mem P j i hw]
    change spinFrameMetric A i z =
      Complex.normSq (P.change i j ((S.chart j).symm ((S.chart j) ((S.chart i).symm z)))) * _
    rw [he,Complex.normSq_eq_norm_sq]
    change spinFrameMetric A i z = ‖P.change i j ((S.chart i).symm z)‖ ^ 2 *
      spinFrameMetric A j ((S.chart j) ((S.chart i).symm z))
    simpa only [mul_comm] using hh.symm

end ArithCoh.Jorgenson.Degeneration.SpinGeometry
