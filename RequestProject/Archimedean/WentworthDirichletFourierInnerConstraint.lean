module

public import RequestProject.Archimedean.WentworthOriginalFourierInnerCircle
public import RequestProject.Archimedean.ComplexFibreSmoothCircleTraceCutoffIndependence
public import RequestProject.Archimedean.ComplexFibreDirichletBoundaryRealTraceZero
public import RequestProject.Archimedean.ComplexFibreScalarDirichletMinimizer

set_option autoImplicit false

/-!
# Original constrained minimizer has EXACT prescribed inner Fourier trace

Combine three independently developed ACTUAL geometric mechanisms:

1. The canonical-unit-free original global smooth Fourier datum has
   exp((a-b)|n|) times its genuine real Haar cosine/sine mode at a.
2. The ORIGINAL constrained Dirichlet minimizer differs from that
   global smooth datum by a variation that vanishes on the actual
   open coordinate disk.
3. The genuine completed graph's boundary real trace of such a
   variation is zero at the disk radius (not merely almost everywhere
   inside the disk).

Consequently, we now have an ACTUAL Euler harmonic minimizer whose
completed INNER boundary trace consists of exactly one real Fourier
component. This is no longer a desired or supplied boundary equality.

The remaining analytic-to-geometric attachment is to compare these
completed inner traces with the smooth harmonic exterior restrictions
as r ↓ a and to obtain a UNIFORM L² bound on a fixed outer circle.
Those inputs plus the separately proved high-frequency damping and
H²→H¹ interpolation yield the original two-mode harmonic graph lifts.

No Lean/lake compilation or kernel audit was performed.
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
local instance fourierInnerConstraintTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)

local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance fourierInnerConstraintNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- ACTUAL Dirichlet Euler minimizer with the genuine finite-Fourier
prescribed INNER Haar L² value. The theorem constructs the minimizer,
not an abstract pair of boundary functions or an assumed harmonic
extension. The Euler equation refers to its original compact-surface
completed energy derivative and disk-vanishing variation space. -/
theorem exists_complexFibreDirichletFourierMinimizer_innerRealTrace
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    let hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
      (Metric.closedBall_subset_closedBall
        (Real.exp_le_exp.mpr hab.le)).trans hBj
    let f := complexFibreRealFourierSmoothScalar
      C σ hSmooth j b hBj L n
    ∃ g : G,
      g - complexFibreScalarEnergyGraphOfSmooth
        C σ hSmooth P A f ∈
        complexFibreScalarDirichletVariations
          C σ hSmooth P A j a ∧
      (∀ w : complexFibreScalarDirichletVariations
          C σ hSmooth P A j a,
        inner ℂ
          (complexFibreIntegratedGlobalGraphDerivative
            C σ hSmooth O P A H g)
          (complexFibreIntegratedGlobalGraphDerivative
            C σ hSmooth O P A H (w : G)) = 0) ∧
      complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j a hAj g =
        (Real.exp (a - b) ^ n.natAbs : ℝ) • modePartH L n := by
  dsimp only
  let hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target :=
    (Metric.closedBall_subset_closedBall
      (Real.exp_le_exp.mpr hab.le)).trans hBj
  let f := complexFibreRealFourierSmoothScalar
    C σ hSmooth j b hBj L n
  let F : G := complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f
  let T := complexFibreIntegratedRealCircleTraceAt
    C σ hSmooth P A j a hAj
  obtain ⟨g, hV, hEuler, _⟩ :=
    complexFibreScalarDirichletMinimizer_smooth_exists
      C σ hSmooth P A j a f
  have hZero : T (g - F) = 0 :=
    complexFibreScalarDirichletVariation_boundaryRealTrace_zero
      C σ hSmooth P A j a hAj (g - F) hV
  have hSame : T g = T F := by
    have h := hZero
    rw [map_sub, sub_eq_zero] at h
    exact h
  have hInput :
      T F = (Real.exp (a - b) ^ n.natAbs : ℝ) • modePartH L n := by
    calc
      T F = complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j a hAj f :=
        complexFibreIntegratedRealCircleTraceAt_ofSmooth
          C σ hSmooth P A j a hAj f
      _ = complexFibreScalarCircleTraceLinearMap
          C σ hSmooth j b hBj a
          (complexFibreSmoothScalarRealPart C σ hSmooth f) :=
        complexFibreSmoothScalarRealCircleTraceAt_cutoff_eq
          C σ hSmooth f j a b hab.le hAj hBj
      _ = (Real.exp (a - b) ^ n.natAbs : ℝ) • modePartH L n :=
        complexFibreRealFourierSmoothScalar_innerCircle_trace
          C σ hSmooth j a b hab.le hBj L n
  exact ⟨g, hV, hEuler, hSame.trans hInput⟩

end ArithCoh.Archimedean
end
