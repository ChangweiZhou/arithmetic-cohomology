module

public import RequestProject.Archimedean.WentworthEulerSmoothExteriorFixedOuter
public import RequestProject.Archimedean.ComplexFibreExteriorCutoffRealTraceLocality
public import RequestProject.Archimedean.ComplexFibreScalarDirichletExteriorRealization

set_option autoImplicit false

/-!
# ONE actual smooth harmonic Euler exterior represents TWO completed traces

The original Euler exterior cutoff construction produces χ and a globally
smooth scalar F with χ=1 on the true exterior annulus and the exact
scalar-area L² identity F=χ*g. The already proved annular locality
theorem identifies the completed real-Haar trace of g with the
ordinary smooth real trace of this SAME F on EVERY selected circle
strictly outside the harmonic threshold r.

We explicitly attach two circles r<s<c at once, rather than choosing
unrelated representatives at the inner and outer points needed
for the three-circle high-frequency argument. The original Euler
minimizer need not be smooth on its constrained boundary a.

Source-only; no Lean/lake compilation or recursive axiom audit.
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

local instance eulerTwoCircleTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H

local instance eulerTwoCircleNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- A SINGLE globally smooth real harmonic exterior scalar realizes
the SAME original completed Euler input at BOTH distinct physical
boundary circles s,c. Both equalities are actual Haar-L² identities. -/
theorem exists_complexFibreEuler_smoothExterior_twoRealCircleTraces
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a r s c : ℝ) (har : a < r) (hrs : r < s) (hsc : s < c)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G)
    (hEuler : ∀ w : complexFibreScalarDirichletVariations
        C σ hSmooth P A j a,
      inner ℂ (D g) (D (w : G)) = 0) :
    let hSj : Metric.closedBall (0 : ℂ) (Real.exp s) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
      (Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr hsc.le)).trans hCj
    ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
      (complexFibreSmoothScalarRealPart C σ hSmooth F ∈
        complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r) ∧
      (complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j s hSj F =
       complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j s hSj g) ∧
      (complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j c hCj F =
       complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j c hCj g) := by
  dsimp only
  let hSj : Metric.closedBall (0 : ℂ) (Real.exp s) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hsc.le)).trans hCj
  let hRj : Metric.closedBall (0 : ℂ) (Real.exp r) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr (hrs.trans hsc).le)).trans hCj
  obtain ⟨χ, F, _hSupp, hOne, _hReal, hProduct, hHarm⟩ :=
    complexFibreScalarDirichletEuler_exterior_realization
      C σ hSmooth P A j a r har hRj g hEuler
  let tS : ℝ := (r + s) / 2
  let tC : ℝ := (r + c) / 2
  have hrtS : r < tS := by dsimp [tS]; linarith
  have htSs : tS < s := by dsimp [tS]; linarith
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
  have hEqC :
      complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j c hCj g =
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j c hCj F :=
    complexFibreExteriorCutoff_realCircleTrace_eq_smooth
      C σ hSmooth P A j r tC c hrtC htCc hCj
      g χ F hOne hProduct
  exact ⟨F, hHarm, hEqS.symm, hEqC.symm⟩

end ArithCoh.Archimedean
end
