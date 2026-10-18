module

public import RequestProject.Archimedean.ComplexFibreSmoothHarmonicExteriorTraceApprox

set_option autoImplicit false

/-!
# Actual original smooth HARMONIC exterior traces converge to the datum trace

The exterior harmonic realization F_a is produced by the ACTUAL
Dirichlet Euler minimizer and ORIGINAL scalar cutoff construction.
At each a<b, it is smooth on the original compact curve, its real
part is harmonic outside a genuine intermediate geometric circle,
and its Haar-L² trace at b has the derivative-only O(sqrt(b-a))
error proved from the genuine Dirichlet energy.

Choosing such an F_a at each a<b yields strong convergence in the
TRUE probability-Haar boundary Hilbert space, rather than in an
auxiliary graph-trace model.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance smoothHarmonicTraceConvergenceTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance smoothHarmonicTraceConvergenceMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance smoothHarmonicTraceConvergenceBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
local instance smoothHarmonicTraceConvergenceNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- For every inner radius a<b, select the ORIGINAL smooth scalar
harmonic exterior realization from the established constructive
Euler-minimizer approximation theorem. The first component is its
physical exterior threshold radius; the second is the literal
global smooth scalar on the complex fibre. -/
noncomputable def complexFibreSmoothHarmonicExteriorTraceApproxChoice
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : G) (a : ℝ) :
    ℝ × complexFibreSmoothScalarSubmodule C σ hSmooth := by
  classical
  by_cases hab : a < b
  · let e :=
      exists_complexFibreSmoothHarmonicExterior_realTrace_approx_short
        C σ hSmooth P A j a b hab hBj f
    let r : ℝ := Classical.choose e
    let hr := Classical.choose_spec e
    exact (r, Classical.choose hr.2.2)
  · exact (b, 0)

/-- The chosen actual smooth scalar has a real harmonic exterior
representative and the precise completed derivative-energy bound;
the radius threshold lies strictly between a and b. -/
theorem complexFibreSmoothHarmonicExteriorTraceApproxChoice_spec
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : G) (a : ℝ) (hab : a < b) :
    a < (complexFibreSmoothHarmonicExteriorTraceApproxChoice
        C σ hSmooth P A j b hBj f a).1 ∧
    (complexFibreSmoothHarmonicExteriorTraceApproxChoice
        C σ hSmooth P A j b hBj f a).1 < b ∧
    complexFibreSmoothScalarRealPart C σ hSmooth
      (complexFibreSmoothHarmonicExteriorTraceApproxChoice
        C σ hSmooth P A j b hBj f a).2 ∈
      complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j
        (complexFibreSmoothHarmonicExteriorTraceApproxChoice
          C σ hSmooth P A j b hBj f a).1 ∧
    ‖complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj
        (complexFibreSmoothHarmonicExteriorTraceApproxChoice
          C σ hSmooth P A j b hBj f a).2 -
      complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj f‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ((b - a) * (16 * ‖D f‖ ^ 2)) := by
  let e :=
    exists_complexFibreSmoothHarmonicExterior_realTrace_approx_short
      C σ hSmooth P A j a b hab hBj f
  have hr := Classical.choose_spec e
  have hF := Classical.choose_spec hr.2.2
  change
    a < (if h : a < b then
      ((Classical.choose (exists_complexFibreSmoothHarmonicExterior_realTrace_approx_short
        C σ hSmooth P A j a b h hBj f)),
       Classical.choose (Classical.choose_spec
          (exists_complexFibreSmoothHarmonicExterior_realTrace_approx_short
            C σ hSmooth P A j a b h hBj f)).2.2)
      else (b, 0)).1 ∧
    _ ∧ _ ∧ _
  rw [dif_pos hab]
  exact ⟨hr.1, hr.2.1, hF.1, hF.2⟩

/-- Strong convergence in genuine probability-Haar L² of the outer
circle traces of ORIGINAL smooth, real harmonic exterior fields,
for every fixed datum in the original completed global graph. -/
theorem complexFibreSmoothHarmonicExteriorTraceApproxChoice_tendsto
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : G) :
    Tendsto
      (fun a : ℝ =>
        complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj
          (complexFibreSmoothHarmonicExteriorTraceApproxChoice
            C σ hSmooth P A j b hBj f a).2)
      (𝓝[<] b)
      (𝓝 (complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj f)) := by
  let F : ℝ → complexFibreSmoothScalarSubmodule C σ hSmooth :=
    fun a => (complexFibreSmoothHarmonicExteriorTraceApproxChoice
      C σ hSmooth P A j b hBj f a).2
  let target := complexFibreIntegratedRealCircleTraceAt
    C σ hSmooth P A j b hBj f
  let rate : ℝ → ℝ :=
    fun a => (2 * Real.pi)⁻¹ * ((b - a) * (16 * ‖D f‖ ^ 2))
  have hr : Tendsto rate (𝓝[<] b) (𝓝 0) := by
    have hc : Continuous rate := by
      dsimp only [rate]
      fun_prop
    have ht := hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] b ≤ 𝓝 b)
    simpa only [rate, sub_self, zero_mul, mul_zero] using ht
  have hBound : ∀ᶠ a : ℝ in 𝓝[<] b,
      ‖complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj (F a) - target‖ ^ 2 ≤ rate a := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (complexFibreSmoothHarmonicExteriorTraceApproxChoice_spec
      C σ hSmooth P A j b hBj f a ha).2.2.2
  have hSq : Tendsto (fun a : ℝ =>
      ‖complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj (F a) - target‖ ^ 2)
      (𝓝[<] b) (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall (fun _ => sq_nonneg _)) hBound hr
  have hRoot := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  change Tendsto (fun a : ℝ =>
      Real.sqrt (‖complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj (F a) - target‖ ^ 2))
      (𝓝[<] b) (𝓝 (Real.sqrt 0)) at hRoot
  have hNorm : Tendsto (fun a : ℝ =>
      ‖complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj (F a) - target‖)
      (𝓝[<] b) (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hRoot
  change Tendsto (fun a : ℝ =>
      complexFibreSmoothScalarRealCircleTraceAt
        C σ hSmooth j b hBj (F a))
      (𝓝[<] b) (𝓝 target)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hNorm

/-- Every completed original real trace lies in the closure of TRUE
ORIGINAL smooth real harmonic exterior traces, with the exterior
radius allowed to shrink arbitrarily close to the target boundary.

This is stronger than the previous closure of completed minimizer
traces and is the direct geometric input for Wentworth §3 density. -/
theorem complexFibreIntegratedRealTrace_mem_closure_smoothHarmonicExterior_traces
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : G) :
    complexFibreIntegratedRealCircleTraceAt
      C σ hSmooth P A j b hBj f ∈
      closure {h : WentworthCircle.H |
        ∃ r : ℝ, r < b ∧
          ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
            complexFibreSmoothScalarRealPart C σ hSmooth F ∈
              complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j r ∧
            h = complexFibreSmoothScalarRealCircleTraceAt
              C σ hSmooth j b hBj F} := by
  have ht :=
    complexFibreSmoothHarmonicExteriorTraceApproxChoice_tendsto
      C σ hSmooth P A j b hBj f
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with a ha
  let p := complexFibreSmoothHarmonicExteriorTraceApproxChoice
    C σ hSmooth P A j b hBj f a
  have hs := complexFibreSmoothHarmonicExteriorTraceApproxChoice_spec
    C σ hSmooth P A j b hBj f a ha
  exact ⟨p.1, hs.2.1, p.2, hs.2.2.1, rfl⟩

end ArithCoh.Archimedean
end
