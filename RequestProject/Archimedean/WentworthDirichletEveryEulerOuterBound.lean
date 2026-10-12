module

public import RequestProject.Archimedean.WentworthDirichletUniformOuterTrace
public import RequestProject.Archimedean.WentworthDirichletEulerTraceUniqueness

set_option autoImplicit false

/-!
# A uniform original outer-circle L² bound for EVERY Euler solution

The earlier geometric minimizer theorem constructed one Euler solution
per constrained disk with a common outer-circle bound. Separately,
the actual Dirichlet Euler comparison showed all solutions with the
same original scalar-area disk data have IDENTICAL real Haar traces.

Combining these two checked-formula candidates proves that the very
same Fourier-supported Euler minimizer used later in Wentworth's H¹
graph-core argument inherits a single, fixed-radius uniform L² bound.

This is a theorem about the original completed geometric Dirichlet
problem, not a stipulated continuation estimate or Poincare inequality.
The unchanged dependencies and this producer are source-only candidates
until kernel checking. No Lean/lake compilation is run here.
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

local instance everyEulerOuterBoundTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H

local instance everyEulerOuterBoundNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- A SINGLE fixed-outer-circle L² constant works for ALL original
Euler minimizers of the same globally smooth prescribed scalar,
not merely for one arbitrarily chosen minimizing representative.

Proof: use the previously constructed bounded Euler solution at
each radius and the actual original trace-uniqueness theorem.
This also handles possible nonuniqueness of the global holomorphic
zero-derivative component without any supplied Poincare estimate. -/
theorem exists_complexFibreDirichlet_uniform_outer_bound_for_every_Euler
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (d c : ℝ) (hdc : d < c)
    (hCj : Metric.closedBall (0 : ℂ) (Real.exp c) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (a : ℝ) (hda : d < a) (hac : a < c)
        (g : G),
        g - complexFibreScalarEnergyGraphOfSmooth
          C σ hSmooth P A f ∈
            complexFibreScalarDirichletVariations
              C σ hSmooth P A j a →
        (∀ w : complexFibreScalarDirichletVariations
            C σ hSmooth P A j a,
          inner ℂ (D g) (D (w : G)) = 0) →
        ‖complexFibreIntegratedRealCircleTraceAt
            C σ hSmooth P A j c hCj g‖ ≤ M := by
  obtain ⟨M, hM, hExist⟩ :=
    exists_complexFibreDirichletMinimizer_uniform_fixedOuterRealTrace
      C σ hSmooth P A j d c hdc hCj f
  refine ⟨M, hM, ?_⟩
  intro a hda hac g hg hEuler
  obtain ⟨g₀, hg₀, hEuler₀, hBound₀⟩ := hExist a hda hac
  have hEq :=
    complexFibreDirichletEuler_sameData_outerRealTrace_eq
      C σ hSmooth P A j d a c hda hdc hCj
      (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)
      g g₀ hg hg₀ hEuler hEuler₀
  rw [hEq]
  exact hBound₀

end ArithCoh.Archimedean
end
