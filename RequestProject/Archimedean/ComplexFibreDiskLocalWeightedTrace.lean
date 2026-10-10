module

public import RequestProject.Archimedean.ChartHeatLocalWeightedTraceAsymptotic
public import RequestProject.Archimedean.ChartHeatLocalResidualResolvent
public import RequestProject.Archimedean.ComplexFibreFrozenResidualResolvent
public import Mathlib.Topology.MetricSpace.Thickening

/-! Concrete local weighted trace inputs for an actual receiving disk.
The selected disk cutoff is included in the original chart with the same
whole-plane function. The literal corrected Q/E kernel and both actual
resolvent time bounds are retained, as are the logarithmic coefficients. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Metric MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

def chartHeatRealTestOnLargerOpen {U Ω : Opens ℂ} (hU : (U : Set ℂ) ⊆ Ω)
    (ψ : 𝓓(U,ℝ)) : 𝓓(Ω,ℝ) where
  toFun := ψ
  contDiff' := ψ.contDiff
  hasCompactSupport' := ψ.hasCompactSupport
  tsupport_subset' := ψ.tsupport_subset.trans hU

theorem chartHeatDiskCutoff_uniformly_one_on_test_support
    {c : ℂ} {r : ℝ} (η : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℂ))
    (ψ : ℂ → ℝ) (hψ : ∀ x ∈ closedBall c r, ψ x = 1) :
    ∃ d > 0, ∀ y ∈ tsupport (η : ℂ → ℂ), ∀ z ∈ ball y d, ψ z = 1 := by
  obtain ⟨d,hd,hsub⟩ := η.hasCompactSupport.exists_thickening_subset_open
    isOpen_ball η.tsupport_subset
  exact ⟨d,hd,fun y hy z hz => hψ z (ball_subset_closedBall
    (hsub (ball_subset_thickening hy d hz)))⟩

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance diskLocalWeightedTracePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

def complexFibreCutoffLocalCorrectedKernel (i : P.frames)
    (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val,ℝ)) :
    ℝ → ℂ → ℂ → ℂ :=
  measureHeatCorrectedKernel (volume : Measure ℂ)
    (chartHeatLocalizedFirstKernel (A.weight i.val) ψ)
    (chartHeatLocalizedFullResidual (A.weight i.val) (H.weight i.val)
      (A.smooth i.val) (H.smooth i.val) (A.positive i.val) (H.positive i.val) ψ)

local notation "τglobal" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "Kloc" => complexFibreCutoffLocalCorrectedKernel C σ hSmooth L P A H

theorem exists_complexFibreDiskLocalWeightedTrace
    (i : P.frames) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hchart : closedBall c (2*r) ⊆ complexFibreLineFrameTarget C σ hSmooth L i.val)
    (hreceiving : closedBall c (2*r) ⊆
      tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P i)) :
    ∃ (ψ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val,ℝ))
      (hψ : ∀ z, ‖ψ z‖ ≤ 1),
      (tsupport ψ ⊆ tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P i)) ∧
      (∀ x ∈ closedBall c r, ψ x = 1) ∧
      ∃ τ > 0, τ ≤ 1 ∧ τ ≤ τglobal ∧
        τ ≤ chartHeatLocalResidualResolventTime (A.weight i.val) (H.weight i.val)
          (A.smooth i.val) (H.smooth i.val) (A.positive i.val) (H.positive i.val) ψ hψ ∧
        ∀ η : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℂ),
          ∃ d > 0, (∀ y ∈ tsupport (η : ℂ → ℂ), ∀ z ∈ ball y d, ψ z = 1) ∧
          ∃ B ≥ 0, ∀ t > 0, t ≤ τ →
            Integrable (fun x : ℂ => η x * Kloc i ψ t x x) ∧
            ‖(∫ x : ℂ, η x * Kloc i ψ t x x) -
              ((∫ x : ℂ, η x * (A.weight i.val x : ℂ)) / ((Real.pi*t : ℝ) : ℂ) -
                (∫ x : ℂ, η x * (chartHeatMetricJetLaplacian
                  (fun y => Real.log (A.weight i.val y)) x : ℂ)) / ((24*Real.pi : ℝ) : ℂ) -
                (∫ x : ℂ, η x * (chartHeatMetricJetLaplacian
                  (fun y => Real.log (H.weight i.val y)) x : ℂ)) / ((8*Real.pi : ℝ) : ℂ))‖ ≤
              B*Real.sqrt t := by
  have hgap : r < 2*r := by linarith
  obtain ⟨ψ₀,hψ₀,hflat,τ₀,hτ₀,hτ₀1,htrace⟩ :=
    exists_chartHeatLocalWeightedTraceAsymptotic
      (Ω := complexFibreLineFrameTarget C σ hSmooth L i.val)
      (A.smooth i.val) (H.smooth i.val) (A.positive i.val) (H.positive i.val) hchart hgap
  let ψ := chartHeatRealTestOnLargerOpen (ball_subset_closedBall.trans hchart) ψ₀
  have hψ : ∀ z, ‖ψ z‖ ≤ 1 := hψ₀
  let τlocal := chartHeatLocalResidualResolventTime (A.weight i.val) (H.weight i.val)
    (A.smooth i.val) (H.smooth i.val) (A.positive i.val) (H.positive i.val) ψ hψ
  have hτlocal : 0 < τlocal := chartHeatLocalResidualResolventTime_pos
    (A.weight i.val) (H.weight i.val) (A.smooth i.val) (H.smooth i.val)
    (A.positive i.val) (H.positive i.val) ψ hψ
  let τ := min τ₀ (min τglobal τlocal)
  have hτ : 0 < τ := lt_min hτ₀
    (lt_min (complexFibreFrozenResidualResolventTime_pos C σ hSmooth L P A H) hτlocal)
  refine ⟨ψ,hψ,ψ₀.tsupport_subset.trans (ball_subset_closedBall.trans hreceiving),hflat,
    τ,hτ,(min_le_left _ _).trans hτ₀1,
    (min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _),?_⟩
  intro η
  obtain ⟨d,hd,huniform⟩ := chartHeatDiskCutoff_uniformly_one_on_test_support η ψ hflat
  obtain ⟨B,hB,herror⟩ := htrace η
  refine ⟨d,hd,huniform,B,hB,?_⟩
  intro t ht htτ
  have htτ₀ : t ≤ τ₀ := htτ.trans (min_le_left _ _)
  obtain ⟨hi,hb⟩ := herror t ht htτ₀
  have hηouter : Function.support (η : ℂ → ℂ) ⊆ ball c (2*r) := by
    intro x hx
    have hxi := η.tsupport_subset (subset_tsupport _ hx)
    exact lt_trans (show dist x c < r from hxi) hgap
  have hdensity : (fun x : ℂ => η x * ((A.weight i.val x * H.weight i.val x : ℝ) : ℂ) *
      chartHeatDiskCorrectedDiagonal (A.weight i.val) (H.weight i.val)
        (A.smooth i.val) (H.smooth i.val) (A.positive i.val) (H.positive i.val) hchart ψ₀ t x) =
      (fun x : ℂ => η x * Kloc i ψ t x x) := by
    funext x
    have h := chartHeatLocalWeightedTraceDensity_eq_kernel (A.weight i.val) (H.weight i.val)
      ((A.smooth i.val).mono (ball_subset_closedBall.trans hchart))
      ((H.smooth i.val).mono (ball_subset_closedBall.trans hchart))
      (fun z hz => A.positive i.val z (hchart (ball_subset_closedBall hz)))
      (fun z hz => H.positive i.val z (hchart (ball_subset_closedBall hz)))
      ψ₀ η hηouter t x
    exact h
  rw [hdensity] at hi
  unfold chartHeatDiskWeightedTrace at hb
  rw [hdensity] at hb
  exact ⟨hi,hb⟩

end ArithCoh.Archimedean
