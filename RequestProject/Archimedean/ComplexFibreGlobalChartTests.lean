module

public import RequestProject.Archimedean.ComplexFibreOpenLineFrameTransportCore
public import RequestProject.Archimedean.ComplexFibreSupportedLineExtension
public import RequestProject.Archimedean.ComplexFibreLineMetricLocalBounds
public import RequestProject.Archimedean.ComplexFibreHausdorff

/-!
# Actual global sections from arbitrary compact chart tests

A compactly supported test coefficient in any actual frame is transported by
its genuine line transition and extended by zero outside the physical frame.
The inverse-chart image of its support is compact, closed, and contained in
the frame source. This proves smoothness across the boundary without any
cutoff, extension, or inverse-localization hypothesis. The resulting map is
complex linear, and its actual dbar has the prescribed chart coefficient.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance globalChartTestsPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The physical compact set determined by the actual chart test. -/
def complexFibreGlobalChartTestCompact
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ)) :
    Set (ComplexRationalPoint C σ) :=
  (complexFibreLineFrameChart C σ hSmooth L i).symm '' tsupport t

theorem complexFibreGlobalChartTestCompact_isCompact
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ)) :
    IsCompact (complexFibreGlobalChartTestCompact C σ hSmooth L i t) :=
  t.hasCompactSupport.image_of_continuousOn
    ((complexFibreLineFrameChart C σ hSmooth L i).continuousOn_symm.mono t.tsupport_subset)

theorem complexFibreGlobalChartTestCompact_subset
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ)) :
    complexFibreGlobalChartTestCompact C σ hSmooth L i t ⊆
      (complexFibreLineFrameChart C σ hSmooth L i).source := by
  rintro _ ⟨z, hz, rfl⟩
  exact (complexFibreLineFrameChart C σ hSmooth L i).map_target (t.tsupport_subset hz)

/-- Literal transported coefficient, zero outside the physical frame. -/
def complexFibreGlobalChartTestCoefficient
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ))
    (j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℂ := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L
  exact if (φ j).symm z ∈ (φ i).source then
    complexFibreLineFrameCoefficient C σ hSmooth L j i z * t ((φ i) ((φ j).symm z))
  else 0

theorem complexFibreGlobalChartTestCoefficient_zero_off_compact
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ))
    (j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : (complexFibreLineFrameChart C σ hSmooth L j).symm z ∉
      complexFibreGlobalChartTestCompact C σ hSmooth L i t) :
    complexFibreGlobalChartTestCoefficient C σ hSmooth L i t j z = 0 := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L
  by_cases hp : (φ j).symm z ∈ (φ i).source
  · have ht : t ((φ i) ((φ j).symm z)) = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hs
      exact hz ⟨(φ i) ((φ j).symm z), hs, (φ i).left_inv hp⟩
    dsimp only [φ] at hp ht
    simp only [complexFibreGlobalChartTestCoefficient, if_pos hp, ht, mul_zero]
  · exact if_neg hp

/-- Ordinary smooth transport on the overlap and local vanishing off the
closed compact support prove smoothness on every receiving chart. -/
theorem complexFibreGlobalChartTestCoefficient_contDiffOn
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ))
    (j : ComplexFibreLineFrameChartIndex C σ L) :
    ContDiffOn ℝ ∞ (complexFibreGlobalChartTestCoefficient C σ hSmooth L i t j)
      (complexFibreLineFrameChart C σ hSmooth L j).target := by
  classical
  letI := complexRationalPoint_t2Space C σ
  let φ := complexFibreLineFrameChart C σ hSmooth L
  intro z hz
  by_cases hp : (φ j).symm z ∈ complexFibreGlobalChartTestCompact C σ hSmooth L i t
  · have hi := complexFibreGlobalChartTestCompact_subset C σ hSmooth L i t hp
    have hzi : z ∈ ((φ j).symm.trans (φ i)).source := ⟨hz, hi⟩
    have hg : ContDiffAt ℝ ∞ (complexFibreLineFrameCoefficient C σ hSmooth L j i) z :=
      (((complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L j i)
        z hzi).restrictScalars (𝕜 := ℝ)).contDiffAt
    have hT : ContDiffAt ℝ ∞ ((φ j).symm.trans (φ i) : ℂ → ℂ) z :=
      (((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L j i)
        z hzi).restrictScalars (𝕜 := ℝ)).contDiffAt
    apply ContDiffAt.contDiffWithinAt
    apply (hg.mul (t.contDiff.contDiffAt.comp z hT)).congr_of_eventuallyEq
    filter_upwards [((φ j).symm.trans (φ i)).open_source.mem_nhds hzi] with w hw
    exact if_pos hw.2
  · have hclosed := (complexFibreGlobalChartTestCompact_isCompact C σ hSmooth L i t).isClosed
    have hnbhd : ∀ᶠ y in 𝓝 ((φ j).symm z),
        y ∉ complexFibreGlobalChartTestCompact C σ hSmooth L i t :=
      hclosed.isOpen_compl.mem_nhds hp
    have hpull := ((φ j).continuousAt_symm hz).eventually hnbhd
    apply ContDiffAt.contDiffWithinAt
    apply (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
    exact hpull.mono (fun w hw =>
      complexFibreGlobalChartTestCoefficient_zero_off_compact C σ hSmooth L i t j w hw)

/-- The actual frame's physical source as an analytic open. -/
def complexFibreGlobalChartTestOpen (i : ComplexFibreLineFrameChartIndex C σ L) :
    ComplexFibreAnalyticOpen C σ :=
  ⟨(complexFibreLineFrameChart C σ hSmooth L i).source,
    (complexFibreLineFrameChart C σ hSmooth L i).open_source⟩

/-- The accepted local frame construction on the receiving overlap. -/
def complexFibreGlobalChartTestLocal
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ)) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L
      (⊤ ⊓ complexFibreGlobalChartTestOpen C σ hSmooth L i) :=
  complexFibreOpenLineZeroFromFrame C σ hSmooth L
    (⊤ ⊓ complexFibreGlobalChartTestOpen C σ hSmooth L i) i
    (fun _ hp => hp.2) t t.contDiff

/-- The direct representative is exactly the accepted supported-extension
coefficient formula with unit weight. Its boundary smoothness was proved above. -/
theorem complexFibreGlobalChartTestCoefficient_eq_supportedValues
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ))
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ j).target}) :
    complexFibreGlobalChartTestCoefficient C σ hSmooth L i t j z.val =
      complexFibreLineZeroSupportedValues C σ hSmooth L ⊤
        (complexFibreGlobalChartTestOpen C σ hSmooth L i) (fun _ => 1)
        (complexFibreGlobalChartTestLocal C σ hSmooth L i t) j z := by
  classical
  by_cases hp : (complexFibreLineFrameChart C σ hSmooth L j).symm z.val ∈
      (complexFibreLineFrameChart C σ hSmooth L i).source
  · simp [complexFibreGlobalChartTestCoefficient, complexFibreLineZeroSupportedValues,
      complexFibreGlobalChartTestOpen, complexFibreGlobalChartTestLocal,
      complexFibreOpenLineZeroFromFrame, hp]
  · simp [complexFibreGlobalChartTestCoefficient, complexFibreLineZeroSupportedValues,
      complexFibreGlobalChartTestOpen, hp]

/-- Actual globally defined smooth line section constructed from the chart test. -/
def complexFibreGlobalChartTest
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ)) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ := by
  refine ⟨complexFibreLineZeroSupportedValues C σ hSmooth L ⊤
      (complexFibreGlobalChartTestOpen C σ hSmooth L i) (fun _ => 1)
      (complexFibreGlobalChartTestLocal C σ hSmooth L i t), ?_, ?_⟩
  · intro j
    exact ⟨complexFibreGlobalChartTestCoefficient C σ hSmooth L i t j,
      (complexFibreGlobalChartTestCoefficient_contDiffOn C σ hSmooth L i t j).mono
        (fun _ hz => hz.1),
      complexFibreGlobalChartTestCoefficient_eq_supportedValues C σ hSmooth L i t j⟩
  · exact complexFibreLineZeroSupportedValues_descent C σ hSmooth L ⊤
      (complexFibreGlobalChartTestOpen C σ hSmooth L i) (fun _ => 1)
      (complexFibreGlobalChartTestLocal C σ hSmooth L i t)

theorem complexFibreGlobalChartTest_apply
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ))
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ j).target}) :
    (complexFibreGlobalChartTest C σ hSmooth L i t).val j z =
      complexFibreGlobalChartTestCoefficient C σ hSmooth L i t j z.val :=
  (complexFibreGlobalChartTestCoefficient_eq_supportedValues C σ hSmooth L i t j z).symm

/-- In the selected frame, the constructed section has literally the input coefficient. -/
theorem complexFibreGlobalChartTest_apply_self
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ))
    (z : ℂ) (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    (complexFibreGlobalChartTest C σ hSmooth L i t).val i ⟨z, hz, mem_univ _⟩ = t z := by
  classical
  rw [complexFibreGlobalChartTest_apply]
  have hp := (complexFibreLineFrameChart C σ hSmooth L i).map_target hz
  simp only [complexFibreGlobalChartTestCoefficient, hp, if_pos,
    complexFibreLineFrameCoefficient_self C σ hSmooth L i z hz,
    (complexFibreLineFrameChart C σ hSmooth L i).right_inv hz, one_mul]

/-- Every coefficient vanishes at physical points outside the constructed compact set. -/
theorem complexFibreGlobalChartTest_zero_off_compact
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ))
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (z : {z : ℂ // z ∈ (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ j).target})
    (hz : (complexFibreLineFrameChart C σ hSmooth L j).symm z.val ∉
      complexFibreGlobalChartTestCompact C σ hSmooth L i t) :
    (complexFibreGlobalChartTest C σ hSmooth L i t).val j z = 0 := by
  rw [complexFibreGlobalChartTest_apply]
  exact complexFibreGlobalChartTestCoefficient_zero_off_compact C σ hSmooth L i t j z.val hz

/-- The constructed global chart-test lift is complex linear. -/
def complexFibreGlobalChartTestLinear (i : ComplexFibreLineFrameChartIndex C σ L) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ) →ₗ[ℂ]
      complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ where
  toFun := complexFibreGlobalChartTest C σ hSmooth L i
  map_add' t u := by
    classical
    apply Subtype.ext
    funext j z
    change (complexFibreGlobalChartTest C σ hSmooth L i (t + u)).val j z =
      (complexFibreGlobalChartTest C σ hSmooth L i t).val j z +
      (complexFibreGlobalChartTest C σ hSmooth L i u).val j z
    simp only [complexFibreGlobalChartTest_apply, complexFibreGlobalChartTestCoefficient]
    split_ifs <;> simp [mul_add]
  map_smul' a t := by
    classical
    apply Subtype.ext
    funext j z
    change (complexFibreGlobalChartTest C σ hSmooth L i (a • t)).val j z =
      a * (complexFibreGlobalChartTest C σ hSmooth L i t).val j z
    simp only [complexFibreGlobalChartTest_apply, complexFibreGlobalChartTestCoefficient]
    split_ifs <;> simp [mul_left_comm]

/-- Differentiating the actual global lift gives exactly the input's local dbar form. -/
theorem complexFibreGlobalChartTest_dbar_apply_self
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ))
    (z : ℂ) (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    (complexFibreOpenLineDbar C σ hSmooth L ⊤
      (complexFibreGlobalChartTest C σ hSmooth L i t)).val i ⟨z, hz, mem_univ _⟩ =
        localDbarForm t z := by
  apply complexFibreOpenLineDbar_apply_of_representative C σ hSmooth L ⊤
    (complexFibreGlobalChartTest C σ hSmooth L i t) i t z
  · intro w
    exact (complexFibreGlobalChartTest_apply_self C σ hSmooth L i t w.val w.property.1).symm

/-- The scalar coefficient of the actual global differential is the Wirtinger derivative. -/
theorem complexFibreGlobalChartTest_dbar_coefficient_self
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ))
    (z : ℂ) (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    (complexFibreOpenLineDbar C σ hSmooth L ⊤
      (complexFibreGlobalChartTest C σ hSmooth L i t)).val i ⟨z, hz, mem_univ _⟩ 1 =
        localDbar t z := by
  rw [complexFibreGlobalChartTest_dbar_apply_self C σ hSmooth L i t z hz]
  change localDbar t z * star (1 : ℂ) = localDbar t z
  simp

end ArithCoh.Archimedean
