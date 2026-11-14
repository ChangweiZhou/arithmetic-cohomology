module

public import RequestProject.Jorgenson.Surface.AtlasPort.LineMetricPairing
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# A genuine integrated Hermitian pairing on smooth line descent sections

Fix the constructed finite subordinate partition P and smooth positive line
coefficient metric H. For each frame i in P, extend
`rho_i(chart_i.symm z) * h_i(z) * conj(f_i(z)) * g_i(z)` by zero outside its
actual chart target, integrate against standard complex Lebesgue volume, and
sum over the finite frames. Compactness of the complex fibre and subordinate
topological supports prove compact support and integrability of every density.

This specifies a positive area choice through P and its actual coordinate
charts. No independence of that area choice, intrinsic volume form, finite
dimensionality, Hodge theorem, or Quillen metric is asserted.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Filter MeasureTheory

open scoped ContDiff Topology ComplexConjugate

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- The compact coordinate carrier of a partition weight. -/
def complexFibreLineL2ChartCarrier
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames) : Set ℂ :=
  (complexFibreLineFrameChart 𝔛 i.val) '' tsupport (P.weight i)

theorem complexFibreLineL2ChartCarrier_isCompact
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames) :
    IsCompact (complexFibreLineL2ChartCarrier 𝔛 P i) := by
  letI := (complexRationalPoint_compactSpace 𝔛)
  exact (isClosed_tsupport (P.weight i)).isCompact.image_of_continuousOn
    ((complexFibreLineFrameChart 𝔛 i.val).continuousOn.mono (P.support i))

theorem complexFibreLineL2ChartCarrier_subset_target
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames) :
    complexFibreLineL2ChartCarrier 𝔛 P i ⊆
      (complexFibreLineFrameChart 𝔛 i.val).target := by
  rintro z ⟨p, hp, rfl⟩
  exact (complexFibreLineFrameChart 𝔛 i.val).map_source (P.support i hp)

/-- Weighted zero extension of an ambient representative. Its values use the
representative only inside the genuine chart target. -/
def complexFibreLineL2ChartExtension
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (F : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ (complexFibreLineFrameChart 𝔛 i.val).target then
    (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) * F z
  else 0

theorem complexFibreLineL2ChartExtension_zero_outside_carrier
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (F : ℂ → ℂ) (z : ℂ)
    (hz : z ∉ complexFibreLineL2ChartCarrier 𝔛 P i) :
    complexFibreLineL2ChartExtension 𝔛 P i F z = 0 := by
  classical
  let φ := complexFibreLineFrameChart 𝔛 i.val
  by_cases ht : z ∈ φ.target
  · have hp : φ.symm z ∉ tsupport (P.weight i) := by
      intro hp
      exact hz ⟨φ.symm z, hp, φ.right_inv ht⟩
    have hw := image_eq_zero_of_notMem_tsupport hp
    change (if z ∈ φ.target then (P.weight i (φ.symm z) : ℂ) * F z else 0) = 0
    simp only [if_pos ht, hw, Complex.ofReal_zero, zero_mul]
  · exact if_neg ht

theorem complexFibreLineL2ChartExtension_hasCompactSupport
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (F : ℂ → ℂ) :
    HasCompactSupport (complexFibreLineL2ChartExtension 𝔛 P i F) :=
  HasCompactSupport.intro (complexFibreLineL2ChartCarrier_isCompact 𝔛 P i)
    (complexFibreLineL2ChartExtension_zero_outside_carrier 𝔛 P i F)

theorem complexFibreLineL2ChartExtension_continuous
    (P : ComplexFibreFiniteFramePartition 𝔛) (i : P.frames)
    (F : ℂ → ℂ)
    (hF : ContinuousOn F (complexFibreLineFrameChart 𝔛 i.val).target) :
    Continuous (complexFibreLineL2ChartExtension 𝔛 P i F) := by
  classical
  let φ := complexFibreLineFrameChart 𝔛 i.val
  rw [continuous_iff_continuousAt]
  intro z
  by_cases ht : z ∈ φ.target
  · have hc : ContinuousAt
        (fun w => (P.weight i (φ.symm w) : ℂ) * F w) z :=
      (Complex.continuous_ofReal.continuousAt.comp
        ((P.smooth i i.val).continuousOn.continuousAt (φ.open_target.mem_nhds ht))).mul
        (hF.continuousAt (φ.open_target.mem_nhds ht))
    apply hc.congr_of_eventuallyEq
    filter_upwards [φ.open_target.mem_nhds ht] with w hw
    exact if_pos hw
  · have hz : z ∉ complexFibreLineL2ChartCarrier 𝔛 P i :=
      fun hz => ht (complexFibreLineL2ChartCarrier_subset_target 𝔛 P i hz)
    apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [(complexFibreLineL2ChartCarrier_isCompact 𝔛 P i).isClosed.isOpen_compl.mem_nhds hz]
      with w hw
    exact complexFibreLineL2ChartExtension_zero_outside_carrier 𝔛 P i F w hw

/-- The chart density of two actual smooth global line descent sections. -/
def complexFibreLineL2Density
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineZeroSubmodule 𝔛) (i : P.frames) : ℂ → ℂ :=
  complexFibreLineL2ChartExtension 𝔛 P i (fun z =>
    complexFibreLineMetricPairing 𝔛 H i.val z
      (complexFibreLineZeroRepresentative 𝔛 f i.val z)
      (complexFibreLineZeroRepresentative 𝔛 g i.val z))

/-- On the actual target the density uses exactly the original section values. -/
theorem complexFibreLineL2Density_apply
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineZeroSubmodule 𝔛) (i : P.frames)
    (z : ℂ) (hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target) :
    complexFibreLineL2Density 𝔛 P H f g i z =
      (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
        complexFibreLineMetricPairing 𝔛 H i.val z
          (f.val i.val ⟨z, hz⟩) (g.val i.val ⟨z, hz⟩) := by
  classical
  simp only [complexFibreLineL2Density, complexFibreLineL2ChartExtension, if_pos hz,
    (complexFibreLineZeroRepresentative_spec 𝔛 f i.val).2 ⟨z, hz⟩,
    (complexFibreLineZeroRepresentative_spec 𝔛 g i.val).2 ⟨z, hz⟩]

theorem complexFibreLineL2Density_zero_outside
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineZeroSubmodule 𝔛) (i : P.frames)
    (z : ℂ) (hz : z ∉ (complexFibreLineFrameChart 𝔛 i.val).target) :
    complexFibreLineL2Density 𝔛 P H f g i z = 0 := by
  classical
  exact if_neg hz

theorem complexFibreLineL2Density_continuous
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineZeroSubmodule 𝔛) (i : P.frames) :
    Continuous (complexFibreLineL2Density 𝔛 P H f g i) := by
  apply complexFibreLineL2ChartExtension_continuous
  exact ((Complex.continuous_ofReal.comp_continuousOn (H.smooth i.val).continuousOn).mul
    (Complex.continuous_conj.comp_continuousOn
      (complexFibreLineZeroRepresentative_spec 𝔛 f i.val).1.continuousOn)).mul
    (complexFibreLineZeroRepresentative_spec 𝔛 g i.val).1.continuousOn

theorem complexFibreLineL2Density_hasCompactSupport
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineZeroSubmodule 𝔛) (i : P.frames) :
    HasCompactSupport (complexFibreLineL2Density 𝔛 P H f g i) :=
  complexFibreLineL2ChartExtension_hasCompactSupport 𝔛 P i _

/-- Integrability is proved against the actual Lebesgue measure on ℂ. -/
theorem complexFibreLineL2Density_integrable
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineZeroSubmodule 𝔛) (i : P.frames) :
    Integrable (complexFibreLineL2Density 𝔛 P H f g i) volume :=
  (complexFibreLineL2Density_continuous 𝔛 P H f g i).integrable_of_hasCompactSupport
    (complexFibreLineL2Density_hasCompactSupport 𝔛 P H f g i)

/-- Finite sum of genuine chart Lebesgue integrals, with no supplied measure,
integrability, positivity or finite-dimensionality interface. -/
def complexFibreLineL2Pairing
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineZeroSubmodule 𝔛) : ℂ :=
  ∑ i : P.frames, ∫ z : ℂ, complexFibreLineL2Density 𝔛 P H f g i z

/-- Conjugate symmetry of the integrated pairing. -/
theorem complexFibreLineL2Pairing_conj_symm
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineZeroSubmodule 𝔛) :
    conj (complexFibreLineL2Pairing 𝔛 P H f g) =
      complexFibreLineL2Pairing 𝔛 P H g f := by
  classical
  unfold complexFibreLineL2Pairing
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · rw [complexFibreLineL2Density_apply 𝔛 P H f g i z hz,
      complexFibreLineL2Density_apply 𝔛 P H g f i z hz,
      map_mul, Complex.conj_ofReal, complexFibreLineMetricPairing_conj_symm]
  · rw [complexFibreLineL2Density_zero_outside 𝔛 P H f g i z hz,
      complexFibreLineL2Density_zero_outside 𝔛 P H g f i z hz, map_zero]

/-- Additivity in the second actual global section. -/
theorem complexFibreLineL2Pairing_add_right
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g k : complexFibreSmoothLineZeroSubmodule 𝔛) :
    complexFibreLineL2Pairing 𝔛 P H f (g + k) =
      complexFibreLineL2Pairing 𝔛 P H f g +
        complexFibreLineL2Pairing 𝔛 P H f k := by
  classical
  unfold complexFibreLineL2Pairing
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_add (complexFibreLineL2Density_integrable 𝔛 P H f g i)
    (complexFibreLineL2Density_integrable 𝔛 P H f k i)]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · simp only [complexFibreLineL2Density_apply 𝔛 P H _ _ i z hz,
      Submodule.coe_add, Pi.add_apply, complexFibreLineMetricPairing_add_right, mul_add]
  · simp only [complexFibreLineL2Density_zero_outside 𝔛 P H _ _ i z hz,
      zero_add]

/-- Complex linearity in the second actual global section. -/
theorem complexFibreLineL2Pairing_smul_right
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineZeroSubmodule 𝔛) (a : ℂ) :
    complexFibreLineL2Pairing 𝔛 P H f (a • g) =
      a * complexFibreLineL2Pairing 𝔛 P H f g := by
  classical
  unfold complexFibreLineL2Pairing
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · simp only [complexFibreLineL2Density_apply 𝔛 P H _ _ i z hz,
      Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
      complexFibreLineMetricPairing_smul_right]
    ring
  · simp only [complexFibreLineL2Density_zero_outside 𝔛 P H _ _ i z hz,
      mul_zero]

/-- Every chart's diagonal real density is pointwise nonnegative. -/
theorem complexFibreLineL2Density_self_re_nonneg
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreSmoothLineZeroSubmodule 𝔛) (i : P.frames) (z : ℂ) :
    0 ≤ (complexFibreLineL2Density 𝔛 P H f f i z).re := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · rw [complexFibreLineL2Density_apply 𝔛 P H f f i z hz,
      complexFibreLineMetricPairing_self, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (P.nonneg i _) (mul_nonneg (H.positive i.val z hz).le
      (Complex.normSq_nonneg _))
  · rw [complexFibreLineL2Density_zero_outside 𝔛 P H f f i z hz]
    exact le_rfl

/-- The diagonal real part is the finite sum of real nonnegative integrals. -/
theorem complexFibreLineL2Pairing_self_re
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreSmoothLineZeroSubmodule 𝔛) :
    (complexFibreLineL2Pairing 𝔛 P H f f).re =
      ∑ i : P.frames, ∫ z : ℂ, (complexFibreLineL2Density 𝔛 P H f f i z).re := by
  unfold complexFibreLineL2Pairing
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (integral_re (complexFibreLineL2Density_integrable 𝔛 P H f f i)).symm

/-- A nonzero global section is detected by a positive-weight actual frame. -/
theorem complexFibreLineL2Density_self_pos_somewhere
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreSmoothLineZeroSubmodule 𝔛) (hf : f ≠ 0) :
    ∃ i : P.frames, ∃ z : ℂ, 0 < (complexFibreLineL2Density 𝔛 P H f f i z).re := by
  classical
  have hn : ∃ j z, f.val j z ≠ 0 := by
    by_contra! h
    apply hf
    apply Subtype.ext
    funext j z
    exact h j z
  obtain ⟨j, z, hz⟩ := hn
  let φ := complexFibreLineFrameChart 𝔛
  let p := (φ j).symm z.val
  have hpj : p ∈ (φ j).source := (φ j).map_target z.property
  have hw : ∃ i : P.frames, 0 < P.weight i p := by
    by_contra! h
    have hzero : ∀ i, P.weight i p = 0 := fun i => le_antisymm (h i) (P.nonneg i p)
    have hone := P.sum_one p
    simp only [hzero, Finset.sum_const_zero] at hone
    exact zero_ne_one hone
  obtain ⟨i, hi⟩ := hw
  have hpi : p ∈ (φ i.val).source :=
    P.support i (subset_tsupport _ (Function.mem_support.mpr hi.ne'))
  have hwi : (φ i.val) p ∈ (φ i.val).target := (φ i.val).map_source hpi
  have hfi : f.val i.val ⟨(φ i.val) p, hwi⟩ ≠ 0 := by
    intro hzero
    have hd := f.property.2 j i.val z.val ⟨z.property, hpi⟩
    change f.val j z = _ at hd
    change f.val j z = complexFibreLineFrameCoefficient 𝔛 j i.val z.val *
      f.val i.val ⟨(φ i.val) p, hwi⟩ at hd
    rw [hzero, mul_zero] at hd
    exact hz hd
  refine ⟨i, (φ i.val) p, ?_⟩
  rw [complexFibreLineL2Density_apply 𝔛 P H f f i _ hwi,
    complexFibreLineMetricPairing_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  change 0 < P.weight i ((φ i.val).symm ((φ i.val) p)) *
    (H.weight i.val ((φ i.val) p) * Complex.normSq (f.val i.val ⟨_, hwi⟩))
  rw [(φ i.val).left_inv hpi]
  exact mul_pos hi (mul_pos (H.positive i.val _ hwi) (Complex.normSq_pos.mpr hfi))

/-- Positive definiteness is derived from continuity, compact support, positive
Lebesgue measure on open sets, and the original coefficient descent law. -/
theorem complexFibreLineL2Pairing_pos
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreSmoothLineZeroSubmodule 𝔛) (hf : f ≠ 0) :
    0 < (complexFibreLineL2Pairing 𝔛 P H f f).re := by
  classical
  rw [complexFibreLineL2Pairing_self_re]
  obtain ⟨i, z, hz⟩ := complexFibreLineL2Density_self_pos_somewhere 𝔛 P H f hf
  apply Finset.sum_pos'
  · intro j _
    exact integral_nonneg (complexFibreLineL2Density_self_re_nonneg 𝔛 P H f j)
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    exact (Complex.continuous_re.comp
      (complexFibreLineL2Density_continuous 𝔛 P H f f i)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      ((complexFibreLineL2Density_hasCompactSupport 𝔛 P H f f i).comp_left (by rfl))
      (complexFibreLineL2Density_self_re_nonneg 𝔛 P H f i) hz.ne'

end ArithCoh.Archimedean.AtlasPort