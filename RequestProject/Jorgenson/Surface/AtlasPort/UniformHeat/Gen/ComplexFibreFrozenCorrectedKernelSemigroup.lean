module

public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSemigroup
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Archimedean.FiniteChartPlaneCountableHilbertBasis
public import RequestProject.Archimedean.HeatKernelSchurKernelUniqueness
public import RequestProject.Archimedean.HeatKernelSchurSpatialComposition
public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedKernelSemigroup
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedArrayContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedArrayInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedArraySemigroup
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedArraySpectralIdentification
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedRange
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenOriginalResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayConvolutionDomain
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayDerivativeTriangle
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayDuhamel
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayWeakEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator
public import RequestProject.Jorgenson.Surface.AtlasPort.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial

/-! The genuine counted operator semigroup determines the literal continuous
corrected kernel. The spatial product is continuous and jointly L2 by the
actual finite target support and uniform positive-time bounds. Thus its
pointwise identity includes the diagonal, without a Mercer assumption. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort.UHG
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (ED : FrozenEnvelopeData 𝔛 P A H)

local instance correctedKernelSemigroupIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance correctedKernelSemigroupIndexTopology : TopologicalSpace P.frames := ⊥
local instance correctedKernelSemigroupIndexDiscrete : DiscreteTopology P.frames := ⟨rfl⟩
local instance correctedKernelSemigroupCountOpenPos :
    Measure.IsOpenPosMeasure (Measure.count : Measure P.frames) :=
  ⟨fun _ _ hU => Measure.count_ne_zero hU⟩

local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "S" => complexFibreFrozenCorrectedCountedSchur 𝔛 P A H ED
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel 𝔛 P A H
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H ED
local notation "D" => complexFibreFrozenCountedTargetSupport 𝔛 P
local notation "B" => ED.B
local notation "b" => ED.b

local instance correctedKernelSemigroupMeasureOpenPos : Measure.IsOpenPosMeasure μ := by
  unfold finiteChartPlaneMeasure
  infer_instance

theorem complexFibreFrozenCorrectedCountedKernel_continuous
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    Continuous (Function.uncurry (Hcorr t)) := by
  have h := complexFibreFrozenCorrectedCountedKernel_stripContinuous 𝔛 P A H ED t ht
  have hc := h.comp (show ContinuousOn (fun p : (P.frames × ℂ) × (P.frames × ℂ) =>
    (t,p.1,p.2)) univ from by fun_prop)
    (fun _ _ => (show t ≤ t ∧ t ≤ τ from ⟨le_rfl,htτ⟩))
  exact continuousOn_univ.mp hc

theorem exists_complexFibreFrozenCorrectedCountedSchur_uniform_bound
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x y, ‖(S t ht htτ).kernel x y‖ ≤ M := by
  let M := B/t + (4*B*b / Real.sqrt t) * (1 - 2*Real.pi*b*Real.sqrt t)⁻¹
  have hsup (x y : P.frames × ℂ) : ‖(S t ht htτ).kernel x y‖ ≤ M := by
    unfold complexFibreFrozenCorrectedCountedSchur
    exact measureHeatCorrectedSchurKernel_sup_bound μ _ _ _ _ _ _ _ x y
  exact ⟨max M 0,le_max_right M 0,fun x y => (hsup x y).trans (le_max_left M 0)⟩

theorem complexFibreFrozenCorrectedCountedSchur_spatialComposition_regular
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hsτ : s ≤ τ) (htτ : t ≤ τ) :
    Continuous (Function.uncurry ((S s hs hsτ).spatialComposition (S t ht htτ)).kernel) ∧
      MemLp (Function.uncurry ((S s hs hsτ).spatialComposition (S t ht htτ)).kernel)
        2 ((μ).prod μ) := by
  obtain ⟨M,hM,hS⟩ := exists_complexFibreFrozenCorrectedCountedSchur_uniform_bound 𝔛 P A H ED hs hsτ
  obtain ⟨N,hN,hT⟩ := exists_complexFibreFrozenCorrectedCountedSchur_uniform_bound 𝔛 P A H ED ht htτ
  have hSc : Continuous (Function.uncurry (S s hs hsτ).kernel) := by
    rw [complexFibreFrozenCorrectedCountedSchur_kernel]
    exact complexFibreFrozenCorrectedCountedKernel_continuous 𝔛 P A H ED hs hsτ
  have hTc : Continuous (Function.uncurry (S t ht htτ).kernel) := by
    rw [complexFibreFrozenCorrectedCountedSchur_kernel]
    exact complexFibreFrozenCorrectedCountedKernel_continuous 𝔛 P A H ED ht htτ
  have hsupport (u : ℝ) (hu : 0 < u) (huτ : u ≤ τ) :
      ∀ x ∉ D, ∀ y, (S u hu huτ).kernel x y = 0 := by
    intro x hx y
    rw [complexFibreFrozenCorrectedCountedSchur_kernel]
    exact complexFibreFrozenCorrectedCountedKernel_target_zero 𝔛 P A H u hx y
  have hfinite := complexFibreFrozenCountedTargetSupport_measure_ne_top 𝔛 P
  refine ⟨(S s hs hsτ).spatialComposition_continuous (S t ht htτ) hSc hTc
    hfinite hM hS hT (hsupport t ht htτ),?_⟩
  exact ((S s hs hsτ).spatialComposition_memLp_two (S t ht htτ)
    (complexFibreFrozenCountedTargetSupport_measurable 𝔛 P)
    hfinite hM hS (hsupport s hs hsτ)).1

theorem complexFibreFrozenCorrectedCountedKernel_semigroup
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (hstτ : s + t ≤ τ)
    (x y : P.frames × ℂ) :
    Hcorr (s + t) x y = ∫ z, Hcorr s x z * Hcorr t z y ∂μ := by
  have hsτ : s ≤ τ := (le_add_of_nonneg_right ht.le).trans hstτ
  have htτ : t ≤ τ := (le_add_of_nonneg_left hs.le).trans hstτ
  obtain ⟨hc,hi⟩ := complexFibreFrozenCorrectedCountedSchur_spatialComposition_regular 𝔛 P A H ED hs ht hsτ htτ
  have hist : MemLp (Function.uncurry (S (s+t) (add_pos hs ht) hstτ).kernel)
      2 ((μ).prod μ) := by
    rw [complexFibreFrozenCorrectedCountedSchur_kernel]
    exact (complexFibreFrozenCorrectedCountedKernel_memLp_two_and_square_bound 𝔛 P A H ED (s+t) (add_pos hs ht) hstτ).1
  have hcst : Continuous (Function.uncurry (S (s+t) (add_pos hs ht) hstτ).kernel) := by
    rw [complexFibreFrozenCorrectedCountedSchur_kernel]
    exact complexFibreFrozenCorrectedCountedKernel_continuous 𝔛 P A H ED (add_pos hs ht) hstτ
  have hop : (S (s+t) (add_pos hs ht) hstτ).operator =
      ((S s hs hsτ).spatialComposition (S t ht htτ)).operator := by
    rw [L2SchurKernel.spatialComposition_operator]
    exact complexFibreFrozenCorrectedCountedSchur_semigroup 𝔛 P A H ED hs ht hstτ
  obtain ⟨ι,hι,⟨e⟩⟩ := exists_finiteChartPlane_countable_hilbertBasis P.frames
  letI : Countable ι := hι
  have hk := (S (s+t) (add_pos hs ht) hstτ).kernel_eq_of_operator_eq_of_continuous
    ((S s hs hsτ).spatialComposition (S t ht htτ)) e hist hi hop hcst hc
  have hxy := congrFun (congrFun hk x) y
  simpa only [L2SchurKernel.spatialComposition_kernel,
    complexFibreFrozenCorrectedCountedSchur_kernel] using hxy

theorem complexFibreFrozenCorrectedCountedKernel_half_time
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (x y : P.frames × ℂ) :
    Hcorr t x y = ∫ z, Hcorr (t/2) x z * Hcorr (t/2) z y ∂μ := by
  have h := complexFibreFrozenCorrectedCountedKernel_semigroup 𝔛 P A H ED
    (half_pos ht) (half_pos ht) (show t/2+t/2 ≤ τ by simpa only [add_halves] using htτ) x y
  simpa only [add_halves] using h

theorem complexFibreFrozenCorrectedCountedKernel_diagonal_half_time
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (x : P.frames × ℂ) :
    Hcorr t x x = ∫ z, Hcorr (t/2) x z * Hcorr (t/2) z x ∂μ :=
  complexFibreFrozenCorrectedCountedKernel_half_time 𝔛 P A H ED ht htτ x x

end ArithCoh.Archimedean.AtlasPort.UHG