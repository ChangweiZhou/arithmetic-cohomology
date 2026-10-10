module

public import RequestProject.Archimedean.ComplexFibreIntegratedGlobalGraph
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! New source separation, 2026-10-10; requires fresh Lean validation.

The literal smooth graph is dense in the genuine original closed graph.
An integrable derivative lets the fixed test functional commute with the
Bochner integral, so the integrated smooth-test equation extends to every
graph test. This producer needs no resolvent, eigenbasis, or regularity of
weak eigenvectors. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance reconstructedSmoothTestPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "F" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth L P A H
local notation "J" => complexFibreIntegratedGlobalGraphInput C σ hSmooth L P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H

local instance reconstructedSmoothTestFormReal : NormedSpace ℝ F :=
  NormedSpace.restrictScalars ℝ ℂ F

/-- Density of the literal original smooth graph extends an integrable
tested equation to every genuine graph test. -/
theorem complexFibreIntegrated_smooth_integrated_tests_extend
    (u₀ uₜ : E) (d : ℝ → F) (t : ℝ)
    (hd : IntervalIntegrable d volume 0 t)
    (hsmooth : ∀ v : ComplexFibreLineEnergySection C σ hSmooth L P A H,
      ⟪complexFibreLineL2Embedding C σ hSmooth L P A H v, uₜ⟫_ℂ =
        ⟪complexFibreLineL2Embedding C σ hSmooth L P A H v, u₀⟫_ℂ -
          ∫ s in 0..t, ⟪complexFibreLineL2SmoothDbar C σ hSmooth L P H A v, d s⟫_ℂ)
    (g : G) :
    ⟪J g, uₜ⟫_ℂ = ⟪J g, u₀⟫_ℂ - ∫ s in 0..t, ⟪D g, d s⟫_ℂ := by
  have hcomm (v : F) :
      (∫ s in 0..t, ⟪v, d s⟫_ℂ) = ⟪v, ∫ s in 0..t, d s⟫_ℂ :=
    (innerSL ℂ v).intervalIntegral_comp_comm hd
  rw [hcomm]
  have heq : (fun z : G => ⟪J z, uₜ⟫_ℂ) =
      (fun z : G => ⟪J z, u₀⟫_ℂ - ⟪D z, ∫ s in 0..t, d s⟫_ℂ) := by
    apply (complexFibreIntegratedGlobalGraphOfSmooth_denseRange C σ hSmooth L P A H).equalizer
      ((J).continuous.inner continuous_const)
      (((J).continuous.inner continuous_const).sub ((D).continuous.inner continuous_const))
    funext v
    change ⟪complexFibreLineL2Embedding C σ hSmooth L P A H v, uₜ⟫_ℂ =
      ⟪complexFibreLineL2Embedding C σ hSmooth L P A H v, u₀⟫_ℂ -
        ⟪complexFibreLineL2SmoothDbar C σ hSmooth L P H A v, ∫ s in 0..t, d s⟫_ℂ
    rw [← hcomm]
    exact hsmooth v
  exact congrFun heq g

end ArithCoh.Archimedean
