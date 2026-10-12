module

public import RequestProject.Archimedean.WentworthFourierEulerQuarticH1Approx
public import RequestProject.Archimedean.WentworthOriginalExteriorCorrectedGraphPair
public import RequestProject.Archimedean.WentworthGraphClosureFromTwoRates
public import RequestProject.Archimedean.ComplexFibreGeometricExteriorDtNClosable

set_option autoImplicit false

/-!
# ORIGINAL compact-surface DtN: each real signed Fourier mode graph lift

The original geometric exterior DtN graph has a canonical real
bounded Fourier correction Q_geom from the original Wronskian
and Parseval estimates. The quartic constrained Euler construction
now produces, for each real Fourier mode, ACTUAL globally smooth
harmonic exteriors with joint Fourier value/|D| error estimates.

The preceding producer proved that EVERY original smooth harmonic
exterior's corrected Fourier pair belongs to the ORIGINAL geometric
DtN graph, without identifying maximal/minimal graph domains.

This module completes the limiting step for ONE arbitrary genuine
real Fourier component L, n, under its independently constructed
mode support and |D|-eigenvector laws:
  Φ(v_n,|D|v_n) ∈ Graph(closure Λ_original).

The proof selects δ_m=δ₀/(m+1) inside the physical collar,
produces SAME-witness smooth harmonic original graph pairs, uses
the actual joint H×H square-root rate closure lemma, then closedness
of the true original minimal geometric graph. No abstract
self-adjointness or Robin solvability theorem is provided as a
hypothesis.

The downstream two-family theorem will instantiate L=Re and L=Im.
Source-only proof candidate; no Lean/lake compilation or audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "E" => realBoundarySubspace
local notation "HC" => WentworthCircle.H

local instance geometricFourierModeClosureTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance geometricFourierModeClosureAmbientInner :
    InnerProductSpace ℝ HC := InnerProductSpace.complexToReal
local instance geometricFourierModeClosureInner :
    InnerProductSpace ℝ E := Submodule.innerProductSpace E
local instance geometricFourierModeClosureComplete :
    CompleteSpace E := realBoundarySubspace_isClosed.completeSpace_coe

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

/-- TRUE original geometric DtN graph closure contains the corrected
signed-Haar Fourier pair for any genuine real Fourier component
having its already established support and |D| eigenvalue properties.

The result is now produced from original scalar harmonic Euler
approximants and explicit quantitative graph convergence, rather
than being listed as an unproved lifting premise. -/
theorem complexFibreActualExterior_realMode_corrected_in_closure
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (d b c : ℝ) (hdb : d < b) (hbc : b < c)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ)
    (hSupport : ∀ k : ℤ, k ≠ n → k ≠ -n →
      coeff (modePartH L n) k = 0)
    (hModeDom : modePartH L n ∈ absDDomain)
    (hModeEigen :
      absD ⟨modePartH L n, hModeDom⟩ =
        (frequency n : ℂ) • modePartH L n) :
    complexFibreActualExteriorCorrectedFourierGraphMap
      C σ hSmooth P A j b c hbc hBj hCj
      (modePartH L n, absD ⟨modePartH L n, hModeDom⟩) ∈
    (complexFibreActualExteriorRealDtNRealOperator
      C σ hSmooth P A j b hBj).closure.graph := by
  let T := complexFibreActualExteriorRealDtNRealOperator
    C σ hSmooth P A j b hBj
  let Φ := complexFibreActualExteriorCorrectedFourierGraphMap
    C σ hSmooth P A j b c hbc hBj hCj
  let S : Set (HC × HC) := {p | Φ p ∈ T.closure.graph}
  have hClosed : IsClosed S := by
    change IsClosed (Φ ⁻¹' (T.closure.graph : Set (E × E)))
    exact (complexFibreActualExteriorRealDtNRealOperator_closure_isClosed
      C σ hSmooth P A j b hBj).preimage Φ.continuous
  let hMode2 : absD ⟨modePartH L n, hModeDom⟩ ∈ absDDomain :=
    absD_real_eigenmode_second_mem
      (modePartH L n) hModeDom (frequency n) hModeEigen
  let hBj' : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hbc.le)).trans hCj
  have hEq : hBj' = hBj := Subsingleton.elim _ _
  let f := complexFibreRealFourierSmoothScalar
    C σ hSmooth j b hBj' L n
  let fG := complexFibreScalarEnergyGraphOfSmooth
    C σ hSmooth P A f
  obtain ⟨M₂, hM₂, hFamily⟩ :=
    exists_complexFibreFourierEuler_quartic_H1_approx
      C σ hSmooth P A j d b c hdb hbc hCj L n
      hSupport hModeDom hModeEigen
  let C₀ : ℝ := (2 * Real.pi)⁻¹ *
    (16 * ‖complexFibreIntegratedGlobalGraphDerivative
      C σ hSmooth O P A
        (complexFibreCanonicalUnitMetric C σ hSmooth) fG‖ ^ 2)
  let D₀ : ℝ := Real.sqrt M₂ +
    ‖absD ⟨absD ⟨modePartH L n, hModeDom⟩, hMode2⟩‖
  let δ₀ : ℝ := min ((b - d) / 2) (1 / 2)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hδ₀ : 0 < δ₀ := by
    dsimp [δ₀]
    apply lt_min
    · have h := sub_pos.mpr hdb
      positivity
    · norm_num
  have hWitness : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ∃ p : HC × HC, p ∈ S ∧
        ‖p.1 - modePartH L n‖ ^ 2 ≤ C₀ * δ ∧
        ‖p.2 - absD ⟨modePartH L n, hModeDom⟩‖ ^ 2 ≤
          Real.sqrt (C₀ * δ) * D₀ := by
    intro δ hδ hδLe
    let a : ℝ := b - δ
    have hab : a < b := by dsimp [a]; linarith
    have hda : d < a := by
      have hh : δ ≤ (b - d) / 2 :=
        hδLe.trans (min_le_left _ _)
      dsimp [a]
      linarith
    have hHalf : b - a ≤ 1 / 2 := by
      have hh : δ ≤ (1 / 2 : ℝ) :=
        hδLe.trans (min_le_right _ _)
      dsimp [a]
      linarith
    obtain ⟨F, hHarm, ⟨hv, hValueSq, hNormalSq⟩⟩ :=
      hFamily a hda hab hHalf
    let r : ℝ := a + (b - a) ^ 4 / 2
    obtain ⟨har, hrs, hsb⟩ :=
      quartic_collars_nested a b hab hHalf
    have hrb : r < b := hrs.trans hsb
    have hCore :
        Φ (complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj F,
          absD ⟨complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j b hBj F, hv⟩) ∈ T.graph := by
      exact complexFibreActualExteriorCorrectedFourierGraphMap_ofSmoothHarmonic
        C σ hSmooth P A j a r b c har hrb hbc hBj hCj F hHarm
    have hGraphInClosure : T.graph ≤ T.closure.graph :=
      LinearPMap.le_graph_of_le (LinearPMap.le_closure T)
    have hMember :
        (complexFibreSmoothScalarRealCircleTraceAt
           C σ hSmooth j b hBj F,
         absD ⟨complexFibreSmoothScalarRealCircleTraceAt
           C σ hSmooth j b hBj F, hv⟩) ∈ S :=
      hGraphInClosure hCore
    have hRateEq :
        (2 * Real.pi)⁻¹ *
          ((b - a) *
            (16 * ‖complexFibreIntegratedGlobalGraphDerivative
              C σ hSmooth O P A
                (complexFibreCanonicalUnitMetric C σ hSmooth) fG‖ ^ 2)) =
        C₀ * δ := by
      dsimp [C₀, a]
      ring
    refine ⟨(complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj F,
      absD ⟨complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj F, hv⟩),
      hMember, ?_, ?_⟩
    · rw [← hEq, ← hRateEq]
      exact hValueSq
    · rw [← hEq, ← hRateEq]
      exact hNormalSq
  have hClosure :
      (modePartH L n, absD ⟨modePartH L n, hModeDom⟩) ∈
        closure S :=
    WentworthGraphClosure.mem_closure_of_two_sqrt_rates
      S (modePartH L n)
      (absD ⟨modePartH L n, hModeDom⟩)
      C₀ D₀ δ₀ hC₀ hD₀ hδ₀ hWitness
  exact (closure_minimal (Set.Subset.rfl) hClosed) hClosure

end ArithCoh.Archimedean
end
