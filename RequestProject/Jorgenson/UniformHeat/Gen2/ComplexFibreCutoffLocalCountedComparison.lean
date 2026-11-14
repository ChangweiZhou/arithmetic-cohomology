module

public import RequestProject.Archimedean.ComplexFibreCutoffLocalGlobalComparison
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedCountedSemigroup
public import RequestProject.Archimedean.ComplexFibreCutoffLocalCountedComparison
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedArrayContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedArrayInitial
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedArraySemigroup
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedArraySpectralIdentification
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSemigroup
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedDuhamel
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedInitial
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedOriginalWeakEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedRange
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedSpectralIdentification
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedStrongContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedTrajectory
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalConvolutionDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalDerivativeTriangle
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenOriginalResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayConvolutionDomain
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayDerivativeTriangle
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayDuhamel
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenReceivedArrayWeakEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraInitial
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalCorrectedDuhamel
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalCorrectedInitial
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalCorrectedSchur
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolventEquation
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolventFamilies
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalVolterraDefectOperator
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreCutoffCorrectedGraph
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreCutoffCorrectedWeakDefect
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreCutoffLocalGlobalComparison
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreCutoffResolventDerivativeTriangle
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreCutoffResolventGraphConvolution
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedArraySpectralIdentification
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSemigroup
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreIntegratedHeatForcingDomain
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreIntegratedHeatForcingEquation
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreIntegratedHeatForcingTriangle
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreIntegratedHeatInhomogeneousComparison

/-! Local source inputs are inserted into one genuine chart component.
Flatness of the local and global cutoffs cancels their two actual initial
multipliers. The received local/global comparison consequently has one
receiving partition weight, with no extra source partition weight. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.UHG.L

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance cutoffLocalCountedComparisonPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance cutoffLocalCountedComparisonIndexMeasurable : MeasurableSpace P.frames := ⊤
local instance cutoffLocalCountedComparisonIndexDecidable : DecidableEq P.frames := Classical.decEq _
local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "V" => finiteChartPlaneL2ToArray P.frames
local notation "Co" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
local notation "R₀" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H
local notation "M₀" => complexFibreFrozenChartMultiplier C σ hSmooth L P
local notation "Heat" => complexFibreIntegratedHeatReal C σ hSmooth L P A H
local notation "Schur" => complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H ED
local notation "τg" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED

variable (j : P.frames)
local notation "R" => complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
local notation "ψg" => complexFibrePartitionTargetCutoff C σ hSmooth L P j

theorem complexFibreFrozenCorrectedCountedSchur_single_flat
    (S : Set ℂ) (u : ChartL2) (hu : ∀ᵐ y ∂volume, y ∉ S → u y = 0)
    (hglobal : ∀ y ∈ S, ψg y = 1)
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τg) :
    (Schur t ht htτ).operator (U (Pi.single j u)) = U (Co (Heat t (R u))) := by
  classical
  have hM : complexFibreFrozenLocalMultiplier C σ hSmooth L P j u = u := by
    apply Lp.ext
    filter_upwards [complexFibreFrozenLocalMultiplier_ae C σ hSmooth L P j u,hu] with y hy hu0
    rw [hy]
    by_cases hyS : y ∈ S
    · simp only [hglobal y hyS,Complex.ofReal_one,one_pow,one_mul]
    · simp only [hu0 hyS,mul_zero]
  have hMsingle : M₀ (Pi.single j u) = Pi.single j u := by
    funext i
    rw [complexFibreFrozenChartMultiplier_apply]
    by_cases hij : i = j
    · subst i
      simpa using hM
    · simp [Pi.single,hij]
  have hRsingle : R₀ (Pi.single j u) = R u := by
    rw [complexFibreFiniteChartSynthesis_apply]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same]
      rfl
    · intro i hi hij
      simp [Pi.single,hij]
    · simp
  have hVU : V (U (Pi.single j u)) = Pi.single j u := by
    funext i
    exact finiteChartPlaneL2Slice_assemble P.frames (Pi.single j u) i
  rw [complexFibreFrozenCorrectedCountedSchur_eq_integratedHeat_comp C σ hSmooth L P A H ED ht htτ]
  change U (Co (Heat t (R₀ (M₀ (V (U (Pi.single j u))))))) = _
  rw [hVU,hMsingle,hRsingle]

variable (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData (A.weight j.val) (H.weight j.val) (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ)

local notation "τl" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "Kl" => chartHeatLocalCorrectedOperator (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "Fop" => chartHeatLocalVolterraDefectOperator (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD

theorem complexFibreCutoffCorrectedOperator_eq_counted_add_defect
    (hψsupport : tsupport ψ ⊆ tsupport ψg)
    (S : Set ℂ) (u : ChartL2) (hu : ∀ᵐ y ∂volume, y ∉ S → u y = 0)
    (hlocal : ∀ y ∈ S, ψ y = 1) (hglobal : ∀ y ∈ S, ψg y = 1)
    {t : ℝ} (ht : 0 < t) (htlocal : t ≤ τl) (htglobal : t ≤ τg) :
    U (Co (R (Kl t u))) = (Schur t ht htglobal).operator (U (Pi.single j u)) +
      U (Co (∫ s in Ioo 0 t, Heat (t-s) (R (Fop s u)))) := by
  have hM : chartCutoffL2Multiplier ψ ψ hψ hψ u = u :=
    chartCutoffL2Multiplier_eq_self_of_support ψ ψ hψ hψ u S hu hlocal hlocal
  have heq := congrArg (fun v : ComplexFibreLineL2 C σ hSmooth L P A H => U (Co v))
    (complexFibreCutoffCorrectedOperator_eq_heat_add_defect C σ hSmooth L P A H ED j ψ hψ LD
      hψsupport ht htlocal htglobal u)
  rw [hM] at heq
  simp only [map_add] at heq
  rw [← complexFibreFrozenCorrectedCountedSchur_single_flat C σ hSmooth L P A H ED j
    S u hu hglobal ht htglobal] at heq
  exact heq

end ArithCoh.Archimedean.UHG.L