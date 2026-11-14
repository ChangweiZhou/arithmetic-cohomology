module

public import RequestProject.Archimedean.ChartHeatLocalCorrectedColumns
public import RequestProject.Archimedean.ComplexFibreContinuousReceivingL2
public import RequestProject.Archimedean.FiniteChartPlaneL2Assembly
public import RequestProject.Archimedean.ComplexFibreFrozenResidualOperator
public import RequestProject.Archimedean.ComplexFibreReceivedLocalCorrectedColumns
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalCorrectedColumns
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalCorrectedInitial
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalCorrectedSchur
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen2.ChartHeatLocalResidualResolventContinuity

/-! The actual received local corrected kernel has counted L2 columns.
Their Bochner integral is the analysis of the existing original receiving
operator applied to the literal local corrected Schur action. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology

namespace ArithCoh.Archimedean.UHG.L

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivedLocalCorrectedColumnsPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)
  (j : P.frames)
  (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
  (hψ : ∀ z, ‖ψ z‖ ≤ 1)
  (LD : LocalEnvelopeData (A.weight j.val) (H.weight j.val) (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ)

local instance receivedLocalCorrectedColumnsIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ₀" => finiteChartPlaneMeasure P.frames
local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "Co" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
local notation "R" => complexFibreFrozenResidualReceivingMap C σ hSmooth L P A H j
local notation "τ" => chartHeatLocalResidualResolventTime (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "F" => measureHeatCorrectedKernel volume (chartHeatLocalizedFirstKernel (A.weight j.val) ψ)
  (chartHeatLocalizedFullResidual (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ)
local notation "Fop" => chartHeatLocalCorrectedOperator (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "Fcol" => chartHeatLocalCorrectedColumn (A.weight j.val) (H.weight j.val)
  (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD
local notation "Fk" => complexFibreReceivedLocalCorrectedKernel C σ hSmooth L P A H j ψ

def complexFibreReceivedLocalCorrectedColumn (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (y : ℂ) :
    Lp ℂ 2 μ₀ := U (Co (R (Fcol t ht htτ y)))

theorem complexFibreReceivedLocalCorrectedColumn_coordinate_ae
    (i : P.frames) (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (y : ℂ) :
    (Co (R (Fcol t ht htτ y)) i : ℂ → ℂ) =ᵐ[volume] fun x => Fk t (i,x) y := by
  have hc : Continuous (fun z => F t z y) :=
    (continuous_chartHeatLocalCorrectedKernel_fixedTime (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD ht htτ).comp
      (f := fun z : ℂ => (z,y)) (continuous_id.prodMk continuous_const)
  have hs : tsupport (fun z => F t z y) ⊆ tsupport ψ := by
    apply closure_minimal _ (isClosed_tsupport ψ)
    intro z hz
    by_contra hn
    exact (Function.mem_support.mp hz)
      (chartHeatLocalCorrectedKernel_target_zero (A.weight j.val) (H.weight j.val)
        (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ t hn y)
  exact complexFibreLineL2FiniteCoordinates_receivingContinuous_ae C σ hSmooth L P A H i j
    (complexFibrePartitionLargerTargetCutoff C σ hSmooth L P j) (fun z => F t z y) hc
    (ψ.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs) (Fcol t ht htτ y)
    (chartHeatLocalCorrectedColumn_ae_eq (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD t ht htτ y)

theorem complexFibreReceivedLocalCorrectedColumn_ae_eq
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) (y : ℂ) :
    (complexFibreReceivedLocalCorrectedColumn C σ hSmooth L P A H j ψ hψ LD t ht htτ y :
      P.frames × ℂ → ℂ) =ᵐ[μ₀] fun x => Fk t x y := by
  have hall : ∀ᵐ z : ℂ ∂volume, ∀ i : P.frames,
      Co (R (Fcol t ht htτ y)) i z = Fk t (i,z) y :=
    ae_all_iff.mpr (fun i => complexFibreReceivedLocalCorrectedColumn_coordinate_ae
      C σ hSmooth L P A H j ψ hψ LD i t ht htτ y)
  have hp := (Measure.quasiMeasurePreserving_snd
    (μ := (Measure.count : Measure P.frames)) (ν := (volume : Measure ℂ))).ae hall
  filter_upwards [finiteChartPlaneL2Assemble_ae P.frames (Co (R (Fcol t ht htτ y))),hp]
    with x hax hxx
  exact hax.trans (hxx x.1)

theorem complexFibreReceivedLocalCorrectedColumn_integrable
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    Integrable (fun y : ℂ => u y •
      complexFibreReceivedLocalCorrectedColumn C σ hSmooth L P A H j ψ hψ LD t ht htτ y) := by
  let T := (U).comp ((Co).comp R)
  have hi := T.integrable_comp
    (chartHeatLocalCorrectedColumn_integrable_and_operator (A.weight j.val) (H.weight j.val)
      (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD ht htτ u).1
  simpa only [T, ContinuousLinearMap.comp_apply, map_smul,
    complexFibreReceivedLocalCorrectedColumn] using hi

theorem complexFibreReceivedLocalCorrectedOperator_eq_integral_columns
    {t : ℝ} (ht : 0 < t) (htτ : t ≤ τ) (u : ChartL2) :
    U (Co (R (Fop t u))) = ∫ y : ℂ, u y •
      complexFibreReceivedLocalCorrectedColumn C σ hSmooth L P A H j ψ hψ LD t ht htτ y := by
  let T := (U).comp ((Co).comp R)
  change T (Fop t u) = _
  have hi := chartHeatLocalCorrectedColumn_integrable_and_operator (A.weight j.val) (H.weight j.val)
    (A.smooth j.val) (H.smooth j.val) (A.positive j.val) (H.positive j.val) ψ hψ LD ht htτ u
  rw [hi.2, ← T.integral_comp_comm hi.1]
  simp only [T, ContinuousLinearMap.comp_apply, map_smul,
    complexFibreReceivedLocalCorrectedColumn]

end ArithCoh.Archimedean.UHG.L