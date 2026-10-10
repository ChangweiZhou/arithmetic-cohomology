module

public import RequestProject.Archimedean.ComplexFibreDiskLocalWeightedTrace
public import RequestProject.Archimedean.ComplexFibrePartitionHeatTraceCoefficients
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Finite integration and coefficient assembly for the actual disk
localization. The analytic comparison lemma below is generic integral
calculus. No actual global/local kernel identity is an input to an asserted
global heat expansion; that final application awaits its genuine producer. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

theorem exists_pos_le_finite_trace_times {ι : Type*} [Fintype ι]
    (T : ι → ℝ) (hT : ∀ i, 0 < T i) : ∃ τ > 0, ∀ i, τ ≤ T i := by
  classical
  have hfinite (s : Finset ι) : ∃ τ > 0, ∀ i ∈ s, τ ≤ T i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,by norm_num,by simp⟩
    | @insert a s ha ih =>
      obtain ⟨τ,hτ,hτs⟩ := ih
      refine ⟨min τ (T a),lt_min hτ (hT a),?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hτs i hi)
  obtain ⟨τ,hτ,hτs⟩ := hfinite Finset.univ
  exact ⟨τ,hτ,fun i => hτs i (Finset.mem_univ i)⟩

theorem norm_integral_sub_le_sqrt_of_finite_support
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f g : X → ℂ} (hf : Integrable f μ) (hg : Integrable g μ)
    {S : Set X} (hS : μ S < ⊤) {B t : ℝ}
    (houtside : ∀ x ∉ S, f x = g x)
    (hbound : ∀ x ∈ S, ‖f x - g x‖ ≤ B * Real.sqrt t) :
    ‖(∫ x, f x ∂μ) - ∫ x, g x ∂μ‖ ≤ (B * μ.real S) * Real.sqrt t := by
  rw [← integral_sub hf hg]
  have hrestrict : (∫ x in S, f x - g x ∂μ) = ∫ x, f x - g x ∂μ :=
    setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun x hx => sub_eq_zero.mpr (houtside x hx))
  rw [← hrestrict]
  calc
    _ ≤ (B * Real.sqrt t) * μ.real S := norm_setIntegral_le_of_norm_le_const hS hbound
    _ = (B * μ.real S) * Real.sqrt t := by ring

theorem norm_finite_trace_error_le
    {ι : Type*} [Fintype ι] (F G M : ι → ℂ) (B C : ι → ℝ) (t : ℝ)
    (hFG : ∀ i, ‖F i - G i‖ ≤ B i * Real.sqrt t)
    (hGM : ∀ i, ‖G i - M i‖ ≤ C i * Real.sqrt t) :
    ‖(∑ i, F i) - ∑ i, M i‖ ≤ (∑ i, (B i + C i)) * Real.sqrt t := by
  classical
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i, ‖F i - M i‖ := norm_sum_le _ _
    _ ≤ ∑ i, (B i + C i) * Real.sqrt t := by
      apply Finset.sum_le_sum
      intro i hi
      calc
        _ ≤ ‖F i - G i‖ + ‖G i - M i‖ := by
          simpa only [dist_eq_norm] using dist_triangle (F i) (G i) (M i)
        _ ≤ B i * Real.sqrt t + C i * Real.sqrt t := add_le_add (hFG i) (hGM i)
        _ = (B i + C i) * Real.sqrt t := by ring
    _ = (∑ i, (B i + C i)) * Real.sqrt t := (Finset.sum_mul _ _ _).symm

def chartHeatIntegratedTraceModel (A H : ℂ → ℝ) (η : ℂ → ℂ) (t : ℝ) : ℂ :=
  (∫ x : ℂ, η x * (A x : ℂ)) / ((Real.pi*t : ℝ) : ℂ) -
    (∫ x : ℂ, η x * (chartHeatMetricJetLaplacian (fun y => Real.log (A y)) x : ℂ)) /
      ((24*Real.pi : ℝ) : ℂ) -
    (∫ x : ℂ, η x * (chartHeatMetricJetLaplacian (fun y => Real.log (H y)) x : ℂ)) /
      ((8*Real.pi : ℝ) : ℂ)

theorem integral_finite_weight_refinement {ι : Type*} [Fintype ι]
    (η : ι → ℂ → ℂ) (ρ f : ℂ → ℂ)
    (hi : ∀ i, Integrable (fun z : ℂ => η i z * f z))
    (hsum : ∀ z, (∑ i, η i z) = ρ z) :
    (∑ i, ∫ z : ℂ, η i z * f z) = ∫ z : ℂ, ρ z * f z := by
  classical
  calc
    _ = ∫ z : ℂ, ∑ i, η i z * f z := (integral_finset_sum _ (fun i _ => hi i)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun z => by
      change (∑ i, η i z * f z) = ρ z * f z
      rw [← Finset.sum_mul,hsum z])

theorem chartHeatIntegratedTraceModel_finite_refinement
    {ι : Type*} [Fintype ι] {Ω : Opens ℂ} {A H : ℂ → ℝ}
    (hA : ContDiffOn ℝ ∞ A Ω) (hH : ContDiffOn ℝ ∞ H Ω)
    (hApos : ∀ z ∈ Ω, 0 < A z) (hHpos : ∀ z ∈ Ω, 0 < H z)
    (η : ι → ℂ → ℂ) (ρ : ℂ → ℂ)
    (hη : ∀ i, Continuous (η i)) (hcompact : ∀ i, HasCompactSupport (η i))
    (hsupport : ∀ i, tsupport (η i) ⊆ Ω)
    (hsum : ∀ z, (∑ i, η i z) = ρ z) (t : ℝ) :
    (∑ i, chartHeatIntegratedTraceModel A H (η i) t) =
      chartHeatIntegratedTraceModel A H ρ t := by
  have hc i := integrable_chartHeatWeightedTraceCoefficients hA hH hApos hHpos
    (hη i) (hcompact i) (hsupport i)
  have harea := integral_finite_weight_refinement η ρ (fun z => (A z : ℂ))
    (fun i => (hc i).1) hsum
  have hlogA := integral_finite_weight_refinement η ρ
    (fun z => (chartHeatMetricJetLaplacian (fun y => Real.log (A y)) z : ℂ))
    (fun i => (hc i).2.1) hsum
  have hlogH := integral_finite_weight_refinement η ρ
    (fun z => (chartHeatMetricJetLaplacian (fun y => Real.log (H y)) z : ℂ))
    (fun i => (hc i).2.2.1) hsum
  simp only [chartHeatIntegratedTraceModel,Finset.sum_sub_distrib,← Finset.sum_div,
    harea,hlogA,hlogH]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance finiteTraceAssemblyPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- The finite disk coefficients recover exactly the already proved
original partition coefficients, including both logarithmic factors. -/
theorem complexFibrePartitionHeatTraceModel_finite_disk_refinement
    (J : P.frames → Type*) [∀ i, Fintype (J i)]
    (η : ∀ i, J i → ℂ → ℂ)
    (hη : ∀ i j, Continuous (η i j))
    (hcompact : ∀ i j, HasCompactSupport (η i j))
    (hsupport : ∀ i j, tsupport (η i j) ⊆ complexFibreLineFrameTarget C σ hSmooth L i.val)
    (hsum : ∀ i z, (∑ j, η i j z) = complexFibrePartitionComplexWeightTest C σ hSmooth L P i z)
    (t : ℝ) :
    (∑ i : P.frames, ∑ j : J i,
      chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) (η i j) t) =
      complexFibrePartitionHeatAreaIntegral C σ hSmooth L P A / ((Real.pi*t : ℝ) : ℂ) -
      complexFibrePartitionHeatAreaLogIntegral C σ hSmooth L P A / ((24*Real.pi : ℝ) : ℂ) -
      complexFibrePartitionHeatLineLogIntegral C σ hSmooth L P H / ((8*Real.pi : ℝ) : ℂ) := by
  have heq (i : P.frames) := chartHeatIntegratedTraceModel_finite_refinement
    (A.smooth i.val) (H.smooth i.val) (A.positive i.val) (H.positive i.val)
    (η i) (complexFibrePartitionComplexWeightTest C σ hSmooth L P i)
    (hη i) (hcompact i) (hsupport i) (hsum i) t
  simp_rw [heq]
  simp only [chartHeatIntegratedTraceModel,Finset.sum_sub_distrib,← Finset.sum_div,
    complexFibrePartitionHeatAreaIntegral,complexFibrePartitionHeatAreaLogIntegral,
    complexFibrePartitionHeatLineLogIntegral]

end ArithCoh.Archimedean
