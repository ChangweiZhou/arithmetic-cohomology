module

public import RequestProject.Archimedean.ComplexFibreGlobalChartGraphLift
public import RequestProject.Archimedean.ChartMetricEnergy
public import RequestProject.Archimedean.ClosedRelationIntegralBound

/-! A compact receiving-chart derivative bound preserving cancellation.
The original form norm is computed from its actual H-weighted pairing. The
resulting linear relation with the plane dbar coefficient is closed before
integration. Its bound compares the two component integrals, not the
integrals of their norms. Fresh Lean validation is required. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Distributions Topology InnerProductSpace

namespace ArithCoh.Archimedean

def chartSupportedTestSubmodule (Ω : Opens ℂ) (S : Set ℂ) : Submodule ℂ 𝓓(Ω, ℂ) where
  carrier := {u | tsupport u ⊆ S}
  zero_mem' := by simp
  add_mem' := fun hu hv => (tsupport_add _ _).trans (union_subset hu hv)
  smul_mem' := fun c u hu => by
    change tsupport (fun z : ℂ => c • u z) ⊆ S
    exact (tsupport_smul_subset_right (fun _ : ℂ => c) (u : ℂ → ℂ)).trans hu

@[simp] theorem mem_chartSupportedTestSubmodule (Ω : Opens ℂ) (S : Set ℂ) (u : 𝓓(Ω, ℂ)) :
    u ∈ chartSupportedTestSubmodule Ω S ↔ tsupport u ⊆ S := Iff.rfl

private theorem originalChart_integral_real_weight_star_mul (w : ℂ → ℝ) (f : ℂ → ℂ) :
    (∫ z : ℂ, (w z : ℂ) * star (f z) * f z) =
      ((∫ z : ℂ, w z * ‖f z‖ ^ 2 : ℝ) : ℂ) := by
  calc
    _ = ∫ z : ℂ, ((w z * ‖f z‖ ^ 2 : ℝ) : ℂ) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        change (w z : ℂ) * star (f z) * f z = ((w z * ‖f z‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
        simp only [Complex.star_def, mul_assoc]
    _ = _ := integral_complex_ofReal

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance globalChartDbarIntegralPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local notation "Y" => ComplexFibreFormL2 C σ hSmooth L P H
local notation "D" => complexFibreIntegratedGlobalGraphDerivative C σ hSmooth L P A H

local instance globalChartDbarIntegralFormReal : NormedSpace ℝ Y :=
  NormedSpace.restrictScalars ℝ ℂ Y

theorem complexFibreGlobalChartGraphTest_derivative_norm_sq
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ)) :
    ‖D (complexFibreGlobalChartGraphTest C σ hSmooth L P A H j u)‖ ^ 2 =
      chartWeightedNormSq (H.weight j) (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) u) := by
  rw [complexFibreGlobalChartGraphTest_derivative, norm_sq_eq_re_inner (𝕜 := ℂ),
    complexFibreSmoothFormToL2_inner, complexFibreIntegratedFormPairing_globalChartTestSection_dbar]
  simp_rw [complexFibreOriginalLineDbarCoefficient_globalChartTest_self]
  rw [originalChart_integral_real_weight_star_mul]
  rfl

theorem exists_complexFibreGlobalChartGraphTest_derivative_bound
    (j : ComplexFibreLineFrameChartIndex C σ L) {S : Set ℂ}
    (hS : IsCompact S) (hsub : S ⊆ complexFibreLineFrameTarget C σ hSmooth L j) :
    ∃ B > 0, ∀ u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ),
      tsupport u ⊆ S →
      ‖D (complexFibreGlobalChartGraphTest C σ hSmooth L P A H j u)‖ ≤
        B * ‖chartTestL2 (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) u)‖ := by
  obtain ⟨c, hc, M, hcM, hb⟩ := exists_positive_chart_weight_bounds
    (H.smooth j).continuousOn (H.positive j) hS hsub
  have hM : 0 < M := hc.trans_le hcM
  refine ⟨Real.sqrt M, Real.sqrt_pos.mpr hM, ?_⟩
  intro u hu
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [complexFibreGlobalChartGraphTest_derivative_norm_sq, mul_pow, Real.sq_sqrt hM.le]
  exact (chartWeightedNormSq_bounds (H.smooth j).continuousOn
    (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) u)
    (fun z hz => hb z (hu (chartDbar_support _ u hz)))).2

def complexFibreGlobalChartDbarRelation
    (j : ComplexFibreLineFrameChartIndex C σ L) (S : Set ℂ) : Submodule ℂ (Y × ChartL2) :=
  LinearMap.range
    ((((D).toLinearMap.comp (complexFibreGlobalChartGraphTest C σ hSmooth L P A H j)).prod
      ((chartTestL2Linear (complexFibreLineFrameTarget C σ hSmooth L j)).comp
        (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j)).toLinearMap)).comp
      (chartSupportedTestSubmodule (complexFibreLineFrameTarget C σ hSmooth L j) S).subtype)

theorem exists_complexFibreGlobalChartDbar_integral_bound
    (j : ComplexFibreLineFrameChartIndex C σ L) {S : Set ℂ}
    (hS : IsCompact S) (hsub : S ⊆ complexFibreLineFrameTarget C σ hSmooth L j) :
    ∃ B > 0, ∀ {Z : Type*} [MeasurableSpace Z] (μ : Measure Z)
      (u : Z → 𝓓(complexFibreLineFrameTarget C σ hSmooth L j, ℂ)),
      (∀ z, tsupport (u z) ⊆ S) →
      Integrable (fun z => D (complexFibreGlobalChartGraphTest C σ hSmooth L P A H j (u z))) μ →
      Integrable (fun z => chartTestL2 (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) (u z))) μ →
      ‖∫ z, D (complexFibreGlobalChartGraphTest C σ hSmooth L P A H j (u z)) ∂μ‖ ≤
        B * ‖∫ z, chartTestL2 (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) (u z)) ∂μ‖ := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibreGlobalChartGraphTest_derivative_bound
    C σ hSmooth L P A H j hS hsub
  refine ⟨B, hB, ?_⟩
  intro Z _ μ u hu hD hd
  let R := complexFibreGlobalChartDbarRelation C σ hSmooth L P A H j S
  have hR : ∀ p ∈ R, ‖p.1‖ ≤ B * ‖p.2‖ := by
    rintro _ ⟨v, rfl⟩
    exact hb v.val ((mem_chartSupportedTestSubmodule _ _ _).mp v.property)
  let g : Z → R.topologicalClosure := fun z =>
    ⟨(D (complexFibreGlobalChartGraphTest C σ hSmooth L P A H j (u z)),
      chartTestL2 (chartDbar (complexFibreLineFrameTarget C σ hSmooth L j) (u z))),
      R.le_topologicalClosure ⟨⟨u z, (mem_chartSupportedTestSubmodule _ _ _).mpr (hu z)⟩, rfl⟩⟩
  have hgm : AEStronglyMeasurable g μ :=
    Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff.mp
      (hD.aestronglyMeasurable.prodMk hd.aestronglyMeasurable)
  exact closedRelation_integral_norm_le R B hR μ g hgm hD hd

end ArithCoh.Archimedean
