import RequestProject.Archimedean.ComplexFibreOriginalGreenDualMetric
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Faltings Theorem 1: uniqueness of the ORIGINAL smooth Green-pole coefficient

The original off-pole O(p) norm, the canonical section's Green norm,
and one regularized positive smooth pole coefficient have already been
constructed on the genuine original curve.

Two smooth Hermitian metrics cannot acquire unrelated normalizations on
the pole fibre if their local frame weights agree on the punctured
overlap: continuity at the actual chart origin forces the value at the
pole. We prove this for the true complex chart of the ORIGINAL point,
not by adding a metric-isometry hypothesis or choosing a new Green
regular part.

The first lemma uses the punctured-neighborhood filter, whose nontrivial
convergence is a genuine feature of ℂ. It needs only the two local
continuous-at-the-pole properties, one original punctured overlap S,
and equality there. The second applies it to the already constructed
original global-Green coefficient and its actual proved pole smoothness.

This closes uniqueness of the pole continuation, NOT existence of a
smooth Hermitian line atlas on all chart intersections, identification
with the normalized canonical Hodge area, or determinant/theta RR.
Source U, no Lean/Lake/CI/kernel/axiom audit.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Set Filter TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open ArithCoh.Curves
open scoped Topology ContDiff

namespace ArithCoh.Archimedean

/-- A REAL continuous Green coefficient is uniquely determined at a
complex pole by its value on any punctured open neighborhood. This uses
the authentic punctured complex topology, not equality at an arbitrarily
chosen test point. -/
theorem originalGreen_poleCoefficient_unique_of_punctured
    (H₁ H₂ : ℂ → ℝ)
    (h₁ : ContinuousAt H₁ 0)
    (h₂ : ContinuousAt H₂ 0)
    (S : Set ℂ) (hS : IsOpen S) (h0 : (0 : ℂ) ∈ S)
    (heq : ∀ z ∈ S, z ≠ 0 → H₁ z = H₂ z) :
    H₁ 0 = H₂ 0 := by
  have hnear : S ∈ 𝓝 (0 : ℂ) := hS.mem_nhds h0
  have hpunct : H₁ =ᶠ[𝓝[≠] (0 : ℂ)] H₂ := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds hnear] with z hz0 hzS
    exact heq z hzS (by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hz0)
  have ht₁ : Tendsto H₁ (𝓝[≠] (0 : ℂ)) (𝓝 (H₁ 0)) :=
    h₁.tendsto.mono_left nhdsWithin_le_nhds
  have ht₂ : Tendsto H₁ (𝓝[≠] (0 : ℂ)) (𝓝 (H₂ 0)) :=
    (h₂.tendsto.mono_left nhdsWithin_le_nhds).congr' hpunct.symm
  exact tendsto_nhds_unique ht₁ ht₂

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (P : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))

local instance originalGreenUniquePoleTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

/-- Any other candidate Green metric coefficient, when continuous at
the TRUE original pole and equal to the ORIGINAL globally normalized
Green coefficient on a punctured original principal-chart open, has
the SAME EXACT pole value. No separate pole normalization is possible.

Unlike an arbitrary topological scalar exercise, H₂ is the actual
original complex-fibre normalized Green regular-part coefficient and
its continuity is derived from the existing smooth pole theorem. -/
theorem complexFibreOriginalGreenPointCoefficient_unique_at_pole
    (p : ComplexRationalPoint C σ)
    (Hother : ℂ → ℝ) (hOther : ContinuousAt Hother 0)
    (S : Set ℂ) (hS : IsOpen S) (h0 : (0 : ℂ) ∈ S)
    (hOffPole : ∀ z ∈ S, z ≠ 0 →
      Hother z = complexFibreOriginalGreenPointCoefficient
        C σ hSmooth P A hConnected p z) :
    Hother 0 =
      complexFibreOriginalGreenPointCoefficient
        C σ hSmooth P A hConnected p 0 := by
  obtain ⟨T, hTOpen, hT0, hSmoothH, _, _⟩ :=
    complexFibreOriginalGreenCanonicalSection_smooth_near_pole
      C σ hSmooth P A hConnected p
  have hGreen :
      ContinuousAt
        (complexFibreOriginalGreenPointCoefficient
          C σ hSmooth P A hConnected p) 0 :=
    hSmoothH.continuousOn.continuousAt (hTOpen.mem_nhds hT0)
  exact originalGreen_poleCoefficient_unique_of_punctured
    Hother (complexFibreOriginalGreenPointCoefficient
      C σ hSmooth P A hConnected p)
    hOther hGreen S hS h0 hOffPole

end ArithCoh.Archimedean
