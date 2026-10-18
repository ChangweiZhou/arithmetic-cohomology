module

public import RequestProject.Archimedean.WentworthEulerSmoothExteriorThreeCircles
public import RequestProject.Archimedean.WentworthEulerExteriorFourierTailParseval

set_option autoImplicit false

/-!
# One original smooth Euler harmonic exterior: all three circle values and tail

The existing original Parseval argument bounds ALL unwanted signed
Fourier coefficients of the smooth Euler exterior on the near-boundary
circle s. The independent geometric three-circle cutoff construction
uses the same completed Euler input and proves its actual smooth
exterior represents the completed trace on s,b,c simultaneously.

The two smooth exterior representatives need not be the same global
function. Their genuine circle traces on s are IDENTICAL because
both equal the same completed trace of g. Therefore the entire
finite-set Parseval bound transfers to the SINGLE geometric harmonic
exterior that also realizes the completed L² trace at the TARGET
circle b and the fixed OUTER circle c.

This closes the witness-coherence issue between the L² minimizer
approximation, the near-inner high-mode tail, and three-circle
Fourier H² smoothing. The remaining step is to combine the summed
H² estimates and obtain joint H¹ convergence; neither it nor the
determinant/bosonization endpoints is claimed here.

Source-only candidate; no Lean/lake compilation or axioms audit.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace ENNReal

namespace ArithCoh.Archimedean

open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance eulerThreeCircleTailTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H

local instance eulerThreeCircleTailNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- Actual original globally smooth F harmonic past r, matching the
SAME completed Euler minimizer g on ALL three actual circles s,b,c,
and inheriting the uniform Parseval estimate on any finite collection
of modes absent at the completed constrained inner radius a. -/
theorem exists_complexFibreEuler_exterior_threeCircle_tail_finset_sq_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a r s b c : ℝ) (har : a < r) (hrs : r < s)
    (hsb : s < b) (hbc : b < c)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G)
    (hEuler : ∀ w : complexFibreScalarDirichletVariations
      C σ hSmooth P A j a,
      inner ℂ (D g) (D (w : G)) = 0)
    (n : ℤ)
    (hTail :
      let hSj : Metric.closedBall (0 : ℂ) (Real.exp s) ⊆
        (complexFibreLineFrameChart C σ hSmooth O j).target :=
        (Metric.closedBall_subset_closedBall
          (Real.exp_le_exp.mpr (hsb.trans hbc).le)).trans hCj
      let hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
        (complexFibreLineFrameChart C σ hSmooth O j).target :=
        (Metric.closedBall_subset_closedBall
          (Real.exp_le_exp.mpr (har.trans hrs).le)).trans hSj
      ∀ (k : ℤ), k ≠ n → k ≠ -n →
        coeff (complexFibreIntegratedRealCircleTraceAt
          C σ hSmooth P A j a hAj g) k = 0) :
    let hSj : Metric.closedBall (0 : ℂ) (Real.exp s) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
      (Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr (hsb.trans hbc).le)).trans hCj
    let hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
      (Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr hbc.le)).trans hCj
    ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
      (complexFibreSmoothScalarRealPart C σ hSmooth F ∈
         complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r) ∧
      (complexFibreSmoothScalarRealCircleTraceAt
         C σ hSmooth j s hSj F =
       complexFibreIntegratedRealCircleTraceAt
         C σ hSmooth P A j s hSj g) ∧
      (complexFibreSmoothScalarRealCircleTraceAt
         C σ hSmooth j b hBj F =
       complexFibreIntegratedRealCircleTraceAt
         C σ hSmooth P A j b hBj g) ∧
      (complexFibreSmoothScalarRealCircleTraceAt
         C σ hSmooth j c hCj F =
       complexFibreIntegratedRealCircleTraceAt
         C σ hSmooth P A j c hCj g) ∧
      ∀ (B : Finset ℤ), (∀ k ∈ B, k ≠ n ∧ k ≠ -n) →
        (∑ k ∈ B, ‖coeff
          (complexFibreSmoothScalarRealCircleTraceAt
            C σ hSmooth j s hSj F) k‖ ^ 2) ≤
          (2 * Real.pi)⁻¹ * ((s - a) * (4 * ‖D g‖ ^ 2)) := by
  dsimp only at hTail ⊢
  let hSj : Metric.closedBall (0 : ℂ) (Real.exp s) ⊆
    (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr (hsb.trans hbc).le)).trans hCj
  let hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
    (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hbc.le)).trans hCj
  obtain ⟨F₁, _hHarm₁, hS₁, _hC₁, hBound₁⟩ :=
    exists_complexFibreEuler_exterior_FourierTail_finset_sq_le
      C σ hSmooth P A j a r s c har hrs
      (hsb.trans hbc) hCj g hEuler n hTail
  obtain ⟨F₂, hHarm₂, hS₂, hB₂, hC₂⟩ :=
    exists_complexFibreEuler_smoothExterior_threeRealCircleTraces
      C σ hSmooth P A j a r s b c har hrs hsb hbc hCj g hEuler
  have hSame :
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j s hSj F₂ =
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j s hSj F₁ :=
    hS₂.trans hS₁.symm
  refine ⟨F₂, hHarm₂, hS₂, hB₂, hC₂, ?_⟩
  intro B hOff
  rw [hSame]
  exact hBound₁ B hOff

end ArithCoh.Archimedean
end
