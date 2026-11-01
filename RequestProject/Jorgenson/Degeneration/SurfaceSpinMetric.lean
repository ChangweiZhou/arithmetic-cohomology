module
public import RequestProject.Jorgenson.Degeneration.SurfaceSpinTransitionProperties
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The intrinsic square-root Hermitian metric of the actual holomorphic
spin atlas. The original conformal tensor law and canonical-square transition
law produce pointwise norm invariance and the isometric square pairing. -/
@[expose] public noncomputable section
open Set Topology
open scoped ContDiff
namespace ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Surface Conformal
variable {M : Type*} [TopologicalSpace M] {S : FiniteHolAtlas M}

def spinFrameMetric (A : AtlasMetric S.chart) (i : S.ι) (z : ℂ) : ℝ :=
  1 / Real.sqrt (A.weight i z)

theorem spinFrameMetric_positive (A : AtlasMetric S.chart) (i : S.ι) {z : ℂ}
    (hz : z ∈ (S.chart i).target) : 0 < spinFrameMetric A i z :=
  one_div_pos.mpr (Real.sqrt_pos.mpr (A.positive i z hz))

theorem spinFrameMetric_smooth (A : AtlasMetric S.chart) (i : S.ι) :
    ContDiffOn ℝ ∞ (spinFrameMetric A i) (S.chart i).target :=
  contDiffOn_const.div ((A.smooth i).sqrt (fun z hz => (A.positive i z hz).ne'))
    (fun z hz => (Real.sqrt_pos.mpr (A.positive i z hz)).ne')

theorem spinFrameMetric_square (A : AtlasMetric S.chart) (i : S.ι) {z : ℂ}
    (hz : z ∈ (S.chart i).target) : spinFrameMetric A i z ^ 2 * A.weight i z = 1 := by
  have hw := A.positive i z hz
  have hr := (Real.sqrt_pos.mpr hw).ne'
  unfold spinFrameMetric
  rw [div_pow,one_pow,div_mul_eq_mul_div,one_mul,Real.sq_sqrt hw.le,div_self hw.ne']

theorem spinFrameMetric_transform (P : SpinAtlas S) (A : AtlasMetric S.chart)
    (i j : S.ι) (p : M) (hp : p ∈ (S.chart i).source ∩ (S.chart j).source) :
    spinFrameMetric A j ((S.chart j) p) * ‖P.change i j p‖ ^ 2 =
      spinFrameMetric A i ((S.chart i) p) := by
  have hz : (S.chart j) p ∈ (transition S.chart j i).source := by
    refine ⟨(S.chart j).map_source hp.2,?_⟩
    change (S.chart j).symm ((S.chart j) p) ∈ (S.chart i).source
    rw [(S.chart j).left_inv hp.2]
    exact hp.1
  have hv : transition S.chart j i ((S.chart j) p) = (S.chart i) p := by
    change (S.chart i) ((S.chart j).symm ((S.chart j) p)) = _
    rw [(S.chart j).left_inv hp.2]
  have hw := A.transform j i ((S.chart j) p) hz
  rw [hv,← P.square i j p hp,Complex.normSq_eq_norm_sq,norm_pow] at hw
  have hr : Real.sqrt (A.weight j ((S.chart j) p)) =
      ‖P.change i j p‖ ^ 2 * Real.sqrt (A.weight i ((S.chart i) p)) := by
    rw [hw,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]
  have hn : ‖P.change i j p‖ ≠ 0 := norm_ne_zero_iff.mpr (P.change_ne_zero i j p hp)
  have hs : Real.sqrt (A.weight i ((S.chart i) p)) ≠ 0 :=
    (Real.sqrt_pos.mpr (A.positive i _ ((S.chart i).map_source hp.1))).ne'
  unfold spinFrameMetric
  rw [hr]
  field_simp

theorem spinPointNorm_invariant (P : SpinAtlas S) (A : AtlasMetric S.chart)
    (i j : S.ι) (p : M) (hp : p ∈ (S.chart i).source ∩ (S.chart j).source) (v : ℂ) :
    spinFrameMetric A j ((S.chart j) p) * ‖P.change i j p * v‖ ^ 2 =
      spinFrameMetric A i ((S.chart i) p) * ‖v‖ ^ 2 := by
  rw [norm_mul,mul_pow,← mul_assoc,spinFrameMetric_transform P A i j p hp]

theorem spinSquarePair_isometric (A : AtlasMetric S.chart) (i : S.ι) {z : ℂ}
    (hz : z ∈ (S.chart i).target) (u v : ℂ) :
    (spinFrameMetric A i z * ‖u‖ ^ 2) * (spinFrameMetric A i z * ‖v‖ ^ 2) =
      ‖u * v‖ ^ 2 / A.weight i z := by
  apply (eq_div_iff (A.positive i z hz).ne').mpr
  rw [norm_mul,mul_pow]
  linear_combination (‖u‖ ^ 2 * ‖v‖ ^ 2) * spinFrameMetric_square A i hz

end ArithCoh.Jorgenson.Degeneration.SpinGeometry
