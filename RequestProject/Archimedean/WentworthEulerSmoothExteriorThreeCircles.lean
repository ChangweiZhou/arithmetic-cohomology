module

public import RequestProject.Archimedean.WentworthEulerSmoothExteriorTwoCircles

set_option autoImplicit false

/-!
# SAME actual harmonic Euler exterior on three physical circles

Fix the constrained Dirichlet disk at a and three exterior circle
r<s<b<c. Reuse the ACTUAL compact-surface Dirichlet Euler cutoff
χ, original globally smooth scalar F=χ*g in scalar-area L², and
the already proved annular real-trace locality.

ONE original F is harmonic on the exterior of r and represents the
completed Euler input at ALL THREE true Haar L² circles s,b,c,
not merely in an auxiliary model or as three unrelated witnesses.

The middle equality is the critical connection for combining the
original O(sqrt(b-a)) completed minimizer trace approximation with
the separately proved three-circle harmonic H² smoothing. No
new boundary regularity is assumed at the constrained radius a.

Source-only proof; Lean/lake compilation and axioms audit not run.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance eulerThreeCircleTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H

local instance eulerThreeCircleNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- ONE constructed geometric smooth harmonic exterior scalar has
simultaneously the SAME original completed real traces on the
moving inner circle s, target circle b, and fixed outer circle c.

The equalities retain physical circle Haar normalization and are
derived separately from the SAME χ*g scalar-area L² identity. -/
theorem exists_complexFibreEuler_smoothExterior_threeRealCircleTraces
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a r s b c : ℝ) (har : a < r) (hrs : r < s)
    (hsb : s < b) (hbc : b < c)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G)
    (hEuler : ∀ w : complexFibreScalarDirichletVariations
        C σ hSmooth P A j a,
      inner ℂ (D g) (D (w : G)) = 0) :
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
        C σ hSmooth P A j c hCj g) := by
  dsimp only
  let hSj : Metric.closedBall (0 : ℂ) (Real.exp s) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr (hsb.trans hbc).le)).trans hCj
  let hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hbc.le)).trans hCj
  let hRj : Metric.closedBall (0 : ℂ) (Real.exp r) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr (hrs.trans hsb |>.trans hbc).le)).trans hCj
  obtain ⟨χ, F, _hSupp, hOne, _hReal, hProduct, hHarm⟩ :=
    complexFibreScalarDirichletEuler_exterior_realization
      C σ hSmooth P A j a r har hRj g hEuler
  let tS : ℝ := (r + s) / 2
  let tB : ℝ := (r + b) / 2
  let tC : ℝ := (r + c) / 2
  have hrtS : r < tS := by dsimp [tS]; linarith
  have htSs : tS < s := by dsimp [tS]; linarith
  have hrtB : r < tB := by dsimp [tB]; linarith
  have htBb : tB < b := by dsimp [tB]; linarith
  have hrtC : r < tC := by dsimp [tC]; linarith
  have htCc : tC < c := by dsimp [tC]; linarith
  have hEqS :
      complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j s hSj g =
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j s hSj F :=
    complexFibreExteriorCutoff_realCircleTrace_eq_smooth
      C σ hSmooth P A j r tS s hrtS htSs hSj
      g χ F hOne hProduct
  have hEqB :
      complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj g =
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj F :=
    complexFibreExteriorCutoff_realCircleTrace_eq_smooth
      C σ hSmooth P A j r tB b hrtB htBb hBj
      g χ F hOne hProduct
  have hEqC :
      complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j c hCj g =
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j c hCj F :=
    complexFibreExteriorCutoff_realCircleTrace_eq_smooth
      C σ hSmooth P A j r tC c hrtC htCc hCj
      g χ F hOne hProduct
  exact ⟨F, hHarm, hEqS.symm, hEqB.symm, hEqC.symm⟩

end ArithCoh.Archimedean
end
