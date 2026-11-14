module

public import RequestProject.Jorgenson.Surface.AtlasPort.LineL2Pairing
public import RequestProject.Jorgenson.Surface.AtlasPort.GradedLineDolbeault

/-!
# A genuine degree-one L² pairing on smooth line-valued one-forms

Fix the constructed finite subordinate partition P and positive line coefficient
metric H. Each chart density is the zero extension of
`rho_i(chart_i.symm z) * h_i(z) * conj(ω_i(z)(1)) * η_i(z)(1)`.
It is integrated against ordinary complex Lebesgue volume and summed over the
finite frames. The existing compact chart-carrier machinery proves continuity,
compact support, and integrability of these actual densities.

Anti-complex linearity makes evaluation at `1` detect zero one-forms. The actual
weighted derivative pullback descent law transfers this detection to a selected
positive-weight frame; no derivative-invertibility or nondegeneracy hypothesis
is introduced. This is degree-one L² data for the specified chart and area
choices. It is not cohomological H¹, a harmonic space, or a Quillen metric.
No independence of the choices, finite-dimensionality, or Hodge theorem is
asserted here.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Filter MeasureTheory

open scoped ContDiff Topology ComplexConjugate

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- The chart density of two actual smooth global line-valued one-forms. -/
def complexFibreLineOneL2Density
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineOneSubmodule 𝔛) (i : P.frames) : ℂ → ℂ :=
  complexFibreLineL2ChartExtension 𝔛 P i (fun z =>
    complexFibreLineMetricPairing 𝔛 H i.val z
      (complexFibreLine01CoefficientRepresentative 𝔛 f i.val z)
      (complexFibreLine01CoefficientRepresentative 𝔛 g i.val z))

/-- On the actual target the density uses exactly the original one-form evaluations at the tangent vector `1`. -/
theorem complexFibreLineOneL2Density_apply
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineOneSubmodule 𝔛) (i : P.frames)
    (z : ℂ) (hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target) :
    complexFibreLineOneL2Density 𝔛 P H f g i z =
      (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm z) : ℂ) *
        complexFibreLineMetricPairing 𝔛 H i.val z
          (f.val i.val ⟨z, hz⟩ 1) (g.val i.val ⟨z, hz⟩ 1) := by
  classical
  simp only [complexFibreLineOneL2Density, complexFibreLineL2ChartExtension, if_pos hz,
    (complexFibreLine01CoefficientRepresentative_spec 𝔛 f i.val).2 ⟨z, hz⟩,
    (complexFibreLine01CoefficientRepresentative_spec 𝔛 g i.val).2 ⟨z, hz⟩]
  rfl

theorem complexFibreLineOneL2Density_zero_outside
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineOneSubmodule 𝔛) (i : P.frames)
    (z : ℂ) (hz : z ∉ (complexFibreLineFrameChart 𝔛 i.val).target) :
    complexFibreLineOneL2Density 𝔛 P H f g i z = 0 := by
  classical
  exact if_neg hz

theorem complexFibreLineOneL2Density_continuous
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineOneSubmodule 𝔛) (i : P.frames) :
    Continuous (complexFibreLineOneL2Density 𝔛 P H f g i) := by
  apply complexFibreLineL2ChartExtension_continuous
  exact ((Complex.continuous_ofReal.comp_continuousOn (H.smooth i.val).continuousOn).mul
    (Complex.continuous_conj.comp_continuousOn
      (complexFibreLine01CoefficientRepresentative_spec 𝔛 f i.val).1.continuousOn)).mul
    (complexFibreLine01CoefficientRepresentative_spec 𝔛 g i.val).1.continuousOn

theorem complexFibreLineOneL2Density_hasCompactSupport
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineOneSubmodule 𝔛) (i : P.frames) :
    HasCompactSupport (complexFibreLineOneL2Density 𝔛 P H f g i) :=
  complexFibreLineL2ChartExtension_hasCompactSupport 𝔛 P i _

/-- Integrability is proved against the actual Lebesgue measure on ℂ. -/
theorem complexFibreLineOneL2Density_integrable
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineOneSubmodule 𝔛) (i : P.frames) :
    Integrable (complexFibreLineOneL2Density 𝔛 P H f g i) volume :=
  (complexFibreLineOneL2Density_continuous 𝔛 P H f g i).integrable_of_hasCompactSupport
    (complexFibreLineOneL2Density_hasCompactSupport 𝔛 P H f g i)

/-- Finite sum of genuine chart Lebesgue integrals, with no supplied measure,
integrability, positivity or finite-dimensionality interface. -/
def complexFibreLineOneL2Pairing
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineOneSubmodule 𝔛) : ℂ :=
  ∑ i : P.frames, ∫ z : ℂ, complexFibreLineOneL2Density 𝔛 P H f g i z

/-- Conjugate symmetry of the integrated pairing. -/
theorem complexFibreLineOneL2Pairing_conj_symm
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineOneSubmodule 𝔛) :
    conj (complexFibreLineOneL2Pairing 𝔛 P H f g) =
      complexFibreLineOneL2Pairing 𝔛 P H g f := by
  classical
  unfold complexFibreLineOneL2Pairing
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_conj]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · rw [complexFibreLineOneL2Density_apply 𝔛 P H f g i z hz,
      complexFibreLineOneL2Density_apply 𝔛 P H g f i z hz,
      map_mul, Complex.conj_ofReal, complexFibreLineMetricPairing_conj_symm]
  · rw [complexFibreLineOneL2Density_zero_outside 𝔛 P H f g i z hz,
      complexFibreLineOneL2Density_zero_outside 𝔛 P H g f i z hz, map_zero]

/-- Additivity in the second actual global one-form. -/
theorem complexFibreLineOneL2Pairing_add_right
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g k : complexFibreSmoothLineOneSubmodule 𝔛) :
    complexFibreLineOneL2Pairing 𝔛 P H f (g + k) =
      complexFibreLineOneL2Pairing 𝔛 P H f g +
        complexFibreLineOneL2Pairing 𝔛 P H f k := by
  classical
  unfold complexFibreLineOneL2Pairing
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_add (complexFibreLineOneL2Density_integrable 𝔛 P H f g i)
    (complexFibreLineOneL2Density_integrable 𝔛 P H f k i)]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · simp only [complexFibreLineOneL2Density_apply 𝔛 P H _ _ i z hz,
      Submodule.coe_add, Pi.add_apply, ContinuousLinearMap.add_apply,
      complexFibreLineMetricPairing_add_right, mul_add]
  · simp only [complexFibreLineOneL2Density_zero_outside 𝔛 P H _ _ i z hz,
      zero_add]

/-- Complex linearity in the second actual global one-form. -/
theorem complexFibreLineOneL2Pairing_smul_right
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineOneSubmodule 𝔛) (a : ℂ) :
    complexFibreLineOneL2Pairing 𝔛 P H f (a • g) =
      a * complexFibreLineOneL2Pairing 𝔛 P H f g := by
  classical
  unfold complexFibreLineOneL2Pairing
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · simp only [complexFibreLineOneL2Density_apply 𝔛 P H _ _ i z hz,
      Submodule.coe_smul, Pi.smul_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      complexFibreLineMetricPairing_smul_right]
    ring
  · simp only [complexFibreLineOneL2Density_zero_outside 𝔛 P H _ _ i z hz,
      mul_zero]

/-- Every chart's diagonal real density is pointwise nonnegative. -/
theorem complexFibreLineOneL2Density_self_re_nonneg
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreSmoothLineOneSubmodule 𝔛) (i : P.frames) (z : ℂ) :
    0 ≤ (complexFibreLineOneL2Density 𝔛 P H f f i z).re := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · rw [complexFibreLineOneL2Density_apply 𝔛 P H f f i z hz,
      complexFibreLineMetricPairing_self, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (P.nonneg i _) (mul_nonneg (H.positive i.val z hz).le
      (Complex.normSq_nonneg _))
  · rw [complexFibreLineOneL2Density_zero_outside 𝔛 P H f f i z hz]
    exact le_rfl

/-- The diagonal real part is the finite sum of real nonnegative integrals. -/
theorem complexFibreLineOneL2Pairing_self_re
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreSmoothLineOneSubmodule 𝔛) :
    (complexFibreLineOneL2Pairing 𝔛 P H f f).re =
      ∑ i : P.frames, ∫ z : ℂ, (complexFibreLineOneL2Density 𝔛 P H f f i z).re := by
  unfold complexFibreLineOneL2Pairing
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  exact (integral_re (complexFibreLineOneL2Density_integrable 𝔛 P H f f i)).symm

/-- A nonzero global one-form is detected by a positive-weight actual frame. -/
theorem complexFibreLineOneL2Density_self_pos_somewhere
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreSmoothLineOneSubmodule 𝔛) (hf : f ≠ 0) :
    ∃ i : P.frames, ∃ z : ℂ, 0 < (complexFibreLineOneL2Density 𝔛 P H f f i z).re := by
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
  have hfi : f.val i.val ⟨(φ i.val) p, hwi⟩ 1 ≠ 0 := by
    intro hcoeff
    have hzero : f.val i.val ⟨(φ i.val) p, hwi⟩ = 0 := by
      ext1 v
      have ha := f.property.2.1 i.val ⟨(φ i.val) p, hwi⟩ v 1
      simpa only [mul_one, hcoeff, mul_zero, ContinuousLinearMap.zero_apply] using ha
    have hd := f.property.2.2 j i.val z.val ⟨z.property, hpi⟩
    change f.val j z = complexFibreLineFrameCoefficient 𝔛 j i.val z.val •
      (f.val i.val ⟨(φ i.val) p, hwi⟩).comp
        (fderiv ℝ ((φ j).symm.trans (φ i.val)) z.val) at hd
    rw [hzero, ContinuousLinearMap.zero_comp] at hd
    apply hz
    ext1 v
    have hv := congrArg (fun A : ℂ →L[ℝ] ℂ => A v) hd
    change f.val j z v = 0
    calc
      _ = (complexFibreLineFrameCoefficient 𝔛 j i.val z.val •
        (0 : ℂ →L[ℝ] ℂ)) v := hv
      _ = complexFibreLineFrameCoefficient 𝔛 j i.val z.val * 0 := rfl
      _ = 0 := mul_zero _
  refine ⟨i, (φ i.val) p, ?_⟩
  rw [complexFibreLineOneL2Density_apply 𝔛 P H f f i _ hwi,
    complexFibreLineMetricPairing_self, ← Complex.ofReal_mul, Complex.ofReal_re]
  change 0 < P.weight i ((φ i.val).symm ((φ i.val) p)) *
    (H.weight i.val ((φ i.val) p) * Complex.normSq (f.val i.val ⟨_, hwi⟩ 1))
  rw [(φ i.val).left_inv hpi]
  exact mul_pos hi (mul_pos (H.positive i.val _ hwi) (Complex.normSq_pos.mpr hfi))

/-- Positive definiteness is derived from continuity, compact support, positive
Lebesgue measure on open sets, and the original weighted one-form pullback descent law. -/
theorem complexFibreLineOneL2Pairing_pos
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreSmoothLineOneSubmodule 𝔛) (hf : f ≠ 0) :
    0 < (complexFibreLineOneL2Pairing 𝔛 P H f f).re := by
  classical
  rw [complexFibreLineOneL2Pairing_self_re]
  obtain ⟨i, z, hz⟩ := complexFibreLineOneL2Density_self_pos_somewhere 𝔛 P H f hf
  apply Finset.sum_pos'
  · intro j _
    exact integral_nonneg (complexFibreLineOneL2Density_self_re_nonneg 𝔛 P H f j)
  · refine ⟨i, Finset.mem_univ _, ?_⟩
    exact (Complex.continuous_re.comp
      (complexFibreLineOneL2Density_continuous 𝔛 P H f f i)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      ((complexFibreLineOneL2Density_hasCompactSupport 𝔛 P H f f i).comp_left (by rfl))
      (complexFibreLineOneL2Density_self_re_nonneg 𝔛 P H f i) hz.ne'

end ArithCoh.Archimedean.AtlasPort