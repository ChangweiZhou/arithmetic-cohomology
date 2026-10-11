module

public import RequestProject.Archimedean.ComplexFibreDirichletOuterRealTraceApproximation

set_option autoImplicit false

/-!
# Strong real trace convergence of the ACTUAL Dirichlet minimizers

For every fixed datum of the original completed Hilbert graph, and any
fixed outer circle strictly contained in an original complex chart,
actual constrained energy minimizers on inner coordinate disks are
available at EVERY smaller radius. The preceding quantitative theorem
gives a uniform O(sqrt(b-a)) estimate for their original completed
real Haar-L² trace at the fixed outer circle.

Choosing one ACTUAL constrained Euler minimizer at each radius, the
outer traces converge strongly in the genuine circle Hilbert space to
the datum's actual original real trace as the inner disk expands.
Neither a prescribed continuation map nor abstract boundary
surjectivity appears. The further identification with the separately
constructed smooth exterior harmonic realization remains a locality
proof obligation.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance dirichletRealTraceConvergenceTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance dirichletRealTraceConvergenceNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- A genuine constrained Euler minimizer is selected at every original
inner radius a<b, using the EXISTENCE theorem proved from projection
on the original closed derivative range. For a≥b the datum itself is
chosen, solely to totalize this auxiliary choice as a function of a. -/
noncomputable def complexFibreDirichletRealTraceApproximationChoice
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : G) (a : ℝ) : G :=
  if hab : a < b then
    Classical.choose (exists_complexFibreScalarDirichletMinimizer_outerRealTrace_approx
      C σ hSmooth P A j a b hab hBj f)
  else f

/-- The chosen object is an actual disk-constrained Euler minimizer and
satisfies the sharp derivative-only exterior trace estimate, whenever
its inner radius lies below the prescribed outer circle. -/
theorem complexFibreDirichletRealTraceApproximationChoice_spec
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : G) (a : ℝ) (hab : a < b) :
    complexFibreScalarDiskRestriction C σ hSmooth P A j a
      (complexFibreDirichletRealTraceApproximationChoice
        C σ hSmooth P A j b hBj f a) =
      complexFibreScalarDiskRestriction C σ hSmooth P A j a f ∧
    (∀ w : complexFibreScalarDirichletVariations
      C σ hSmooth P A j a,
      inner ℂ
        (complexFibreIntegratedGlobalGraphDerivative
          C σ hSmooth O P A H
          (complexFibreDirichletRealTraceApproximationChoice
            C σ hSmooth P A j b hBj f a))
        (complexFibreIntegratedGlobalGraphDerivative
          C σ hSmooth O P A H (w : G)) = 0) ∧
    ‖complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj
        (complexFibreDirichletRealTraceApproximationChoice
          C σ hSmooth P A j b hBj f a) -
      complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj f‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ((b - a) *
        (16 * ‖complexFibreIntegratedGlobalGraphDerivative
          C σ hSmooth O P A H f‖ ^ 2)) := by
  unfold complexFibreDirichletRealTraceApproximationChoice
  rw [dif_pos hab]
  exact Classical.choose_spec
    (exists_complexFibreScalarDirichletMinimizer_outerRealTrace_approx
      C σ hSmooth P A j a b hab hBj f)

/-- The genuine constrained minimizers' original real circle traces
converge strongly to the datum's real trace as a approaches b from
below. In particular, the approximation does not require a bound on
the full norm of the minimizer-minus-datum graph element. -/
theorem complexFibreDirichletRealTraceApproximationChoice_tendsto
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : G) :
    Tendsto
      (fun a : ℝ =>
        complexFibreIntegratedRealCircleTraceAt C σ hSmooth P A j b hBj
          (complexFibreDirichletRealTraceApproximationChoice
            C σ hSmooth P A j b hBj f a))
      (𝓝[<] b)
      (𝓝 (complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj f)) := by
  let T := complexFibreIntegratedRealCircleTraceAt
    C σ hSmooth P A j b hBj
  let g : ℝ → G := complexFibreDirichletRealTraceApproximationChoice
    C σ hSmooth P A j b hBj f
  let rate : ℝ → ℝ := fun a =>
    (2 * Real.pi)⁻¹ * ((b - a) *
      (16 * ‖complexFibreIntegratedGlobalGraphDerivative
        C σ hSmooth O P A H f‖ ^ 2))
  have hRate : Tendsto rate (𝓝[<] b) (𝓝 0) := by
    have hc : Continuous rate := by
      dsimp only [rate]
      fun_prop
    have ht := hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] b ≤ 𝓝 b)
    simpa [rate] using ht
  have hBound : ∀ᶠ a : ℝ in 𝓝[<] b,
      ‖T (g a) - T f‖ ^ 2 ≤ rate a := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (complexFibreDirichletRealTraceApproximationChoice_spec
      C σ hSmooth P A j b hBj f a ha).2.2
  have hSq : Tendsto (fun a : ℝ => ‖T (g a) - T f‖ ^ 2)
      (𝓝[<] b) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun a => sq_nonneg _))
      hBound hRate
  have hRoot := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  change Tendsto (fun a : ℝ => Real.sqrt (‖T (g a) - T f‖ ^ 2))
    (𝓝[<] b) (𝓝 (Real.sqrt 0)) at hRoot
  have hNorm : Tendsto (fun a : ℝ => ‖T (g a) - T f‖)
      (𝓝[<] b) (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hRoot
  change Tendsto (fun a : ℝ => T (g a)) (𝓝[<] b) (𝓝 (T f))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hNorm

end ArithCoh.Archimedean
end
