module

public import RequestProject.Archimedean.ComplexFibreHarmonicExteriorRealTraceApproximation

set_option autoImplicit false

/-!
# Closure of TRUE smooth real harmonic exterior traces

The previous construction gives, at any inner radius a<b and with two
additional strictly nested radii a<r<c<b, an ORIGINAL globally smooth
scalar F whose REAL part is harmonic on the actual geometric exterior
of radius exp(r) and whose ordinary circle trace approximates the
original completed graph datum at radius exp(b).

Here a concrete harmonic exterior F_a is selected for every a<b.
The already proved quantitative inequality gives STRONG convergence
of its ordinary geometric Haar-L² trace, and hence closure of the
genuine harmonic exterior trace set. No prescribed continuation
operator, formal boundary trace, or trace-density assumption occurs.

This proves closure of harmonic exterior traces over the COMPLETED
original real trace range, not yet density in the entire real L²
circle space; the latter requires a separate original smooth
circle-data producer/density theorem.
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
local instance harmonicRealTraceClosureTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
local instance harmonicRealTraceClosureGraphNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- Pick a genuine smooth real harmonic exterior field for each inner
radius a<b, using the already proved ACTUAL Dirichlet projection,
harmonic realization and annular trace locality. The interior
harmonic-exterior threshold is r=(2a+b)/3, and the intermediate
annular-cutoff radius is c=(a+2b)/3. -/
noncomputable def complexFibreHarmonicExteriorRealTraceApproximationChoice
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : G) (a : ℝ) :
    complexFibreSmoothScalarSubmodule C σ hSmooth :=
  if hab : a < b then
    Classical.choose
      (complexFibreScalarDirichletSmoothExteriorTrace_approx_exists
        C σ hSmooth P A j a ((2 * a + b) / 3) ((a + 2 * b) / 3) b
        (by linarith) (by linarith) (by linarith) hBj f)
  else 0

/-- Every selected F_a is genuinely harmonic on the original exterior
and obeys the actual derivative-only trace error bound. -/
theorem complexFibreHarmonicExteriorRealTraceApproximationChoice_spec
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : G) (a : ℝ) (hab : a < b) :
    complexFibreSmoothScalarRealPart C σ hSmooth
      (complexFibreHarmonicExteriorRealTraceApproximationChoice
        C σ hSmooth P A j b hBj f a) ∈
      complexFibreRealHarmonicExteriorSpace C σ hSmooth P A j
        ((2 * a + b) / 3) ∧
    ‖complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj
        (complexFibreHarmonicExteriorRealTraceApproximationChoice
          C σ hSmooth P A j b hBj f a) -
      complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj f‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ((b - a) * (16 * ‖D f‖ ^ 2)) := by
  unfold complexFibreHarmonicExteriorRealTraceApproximationChoice
  rw [dif_pos hab]
  exact Classical.choose_spec
    (complexFibreScalarDirichletSmoothExteriorTrace_approx_exists
      C σ hSmooth P A j a ((2 * a + b) / 3) ((a + 2 * b) / 3) b
      (by linarith) (by linarith) (by linarith) hBj f)

/-- Ordinary Haar-L² traces of genuinely smooth harmonic exterior
fields converge to the ACTUAL original completed real circle trace
of an arbitrary original integrated graph datum as a tends to b. -/
theorem complexFibreHarmonicExteriorRealTraceApproximationChoice_tendsto
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : G) :
    Tendsto
      (fun a : ℝ =>
        complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj
          (complexFibreHarmonicExteriorRealTraceApproximationChoice
            C σ hSmooth P A j b hBj f a))
      (𝓝[<] b)
      (𝓝 (complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj f)) := by
  let T := complexFibreIntegratedRealCircleTraceAt
    C σ hSmooth P A j b hBj
  let F : ℝ → complexFibreSmoothScalarSubmodule C σ hSmooth :=
    complexFibreHarmonicExteriorRealTraceApproximationChoice
      C σ hSmooth P A j b hBj f
  let rate : ℝ → ℝ := fun a =>
    (2 * Real.pi)⁻¹ * ((b - a) * (16 * ‖D f‖ ^ 2))
  have hRate : Tendsto rate (𝓝[<] b) (𝓝 0) := by
    have hc : Continuous rate := by
      dsimp only [rate]
      fun_prop
    have ht := hc.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] b ≤ 𝓝 b)
    simpa only [rate, sub_self, zero_mul, mul_zero] using ht
  have hBound : ∀ᶠ a : ℝ in 𝓝[<] b,
      ‖complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj (F a) - T f‖ ^ 2 ≤ rate a := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (complexFibreHarmonicExteriorRealTraceApproximationChoice_spec
      C σ hSmooth P A j b hBj f a ha).2
  have hSq : Tendsto (fun a : ℝ =>
      ‖complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj (F a) - T f‖ ^ 2)
      (𝓝[<] b) (𝓝 0) :=
    squeeze_zero'
      (Eventually.of_forall (fun a => sq_nonneg _))
      hBound hRate
  have hRoot := Real.continuous_sqrt.continuousAt.tendsto.comp hSq
  change Tendsto (fun a : ℝ =>
    Real.sqrt (‖complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj (F a) - T f‖ ^ 2))
      (𝓝[<] b) (𝓝 (Real.sqrt 0)) at hRoot
  have hNorm : Tendsto (fun a : ℝ =>
      ‖complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj (F a) - T f‖)
      (𝓝[<] b) (𝓝 0) := by
    simpa only [Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hRoot
  change Tendsto (fun a : ℝ =>
    complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj (F a)) (𝓝[<] b) (𝓝 (T f))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hNorm

/-- Every genuine completed REAL trace is in the closure of the actual
smooth harmonic-exterior traces at a fixed original outer circle.
Each witness includes its own derived geometric exterior threshold.
This conclusion is unconditional on other boundary-value problems. -/
theorem complexFibreIntegratedRealTrace_mem_closure_smooth_harmonic_exteriors
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : G) :
    complexFibreIntegratedRealCircleTraceAt
      C σ hSmooth P A j b hBj f ∈
      closure {v : WentworthCircle.H |
        ∃ (a r : ℝ), a < r ∧ r < b ∧
          ∃ F : complexFibreSmoothScalarSubmodule C σ hSmooth,
            complexFibreSmoothScalarRealPart C σ hSmooth F ∈
              complexFibreRealHarmonicExteriorSpace
                C σ hSmooth P A j r ∧
            v = complexFibreSmoothScalarRealCircleTraceAt
              C σ hSmooth j b hBj F} := by
  let F : ℝ → complexFibreSmoothScalarSubmodule C σ hSmooth :=
    complexFibreHarmonicExteriorRealTraceApproximationChoice
      C σ hSmooth P A j b hBj f
  have hLim :=
    complexFibreHarmonicExteriorRealTraceApproximationChoice_tendsto
      C σ hSmooth P A j b hBj f
  apply mem_closure_of_tendsto hLim
  filter_upwards [self_mem_nhdsWithin] with a hab
  let r : ℝ := (2 * a + b) / 3
  have har : a < r := by dsimp [r]; linarith
  have hrb : r < b := by dsimp [r]; linarith
  have hHarm :=
    (complexFibreHarmonicExteriorRealTraceApproximationChoice_spec
      C σ hSmooth P A j b hBj f a hab).1
  refine ⟨a, r, har, hrb, F a, hHarm, rfl⟩

end ArithCoh.Archimedean
end
