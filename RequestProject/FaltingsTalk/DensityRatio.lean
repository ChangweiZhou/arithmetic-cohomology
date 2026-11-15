import RequestProject.Archimedean.ComplexFibreGreenPartitionIndependence

/-! # Faltings talk §2, M1(a): the ratio of two area densities

For two smooth area densities `A, A'` on the same complex fibre `X_σ` (line `O`), the
chart ratio `A'_i(z) / A_i(z)` is a genuine function `r` on `X_σ` (the Jacobian factors of
the transition law cancel). We prove:

* `densityRatio_chart`: `r (φ_i⁻¹ z) = A'_i z / A_i z` in every frame chart;
* `densityRatio_pos`, `densityRatio_continuous`;
* `densityRatio_measure`: `μ_{A'} = μ_A.withDensity r` (same partition `P`);
* `densityRatio_integral`: `∫ F dμ_{A'} = ∫ r F dμ_A` for every `F`;
* `densityRatio_faltingsLaplacian`: `LF_A t = r · LF_{A'} t` pointwise, so the 2-form
  `LF_A t · μ_A` (= `∂∂̄t/πi`) does not depend on the area density.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves ArithCoh.Archimedean
open scoped Topology ENNReal NNReal

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance densityRatioTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance densityRatioMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance densityRatioBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "ch" i => complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i
local notation "cu" p => complexFibreCanonicalUnitFrameChart C σ p

variable (A A' : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- The ratio `dμ_{A'}/dμ_A`, read in the canonical chart at the point. -/
def densityRatio (p : ComplexRationalPoint C σ) : ℝ :=
  A'.weight (cu p) ((ch (cu p)) p) / A.weight (cu p) ((ch (cu p)) p)

/-- Chart independence: in every frame chart the ratio is the quotient of the weights. -/
theorem densityRatio_chart (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (ch i).target) :
    densityRatio C σ hSmooth A A' ((ch i).symm z) = A'.weight i z / A.weight i z := by
  set p := (ch i).symm z
  set j := cu p
  have hpj : p ∈ (ch j).source := complexFibreLineFrameChart_mem_source C σ hSmooth O j
  have hzt : z ∈ ((ch i).symm.trans (ch j)).source := ⟨hz, hpj⟩
  have hT : ((ch i).symm.trans (ch j)) z = (ch j) p := rfl
  have h1 := A.transition i j z hzt
  have h2 := A'.transition i j z hzt
  rw [hT] at h1 h2
  have hd : Complex.normSq (deriv ((ch i).symm.trans (ch j)) z) ≠ 0 := by
    intro h0
    have hp := A.positive i z hz
    rw [h1, h0, zero_mul] at hp
    exact lt_irrefl _ hp
  rw [h1, h2, mul_div_mul_left _ _ hd]
  rfl

theorem densityRatio_pos (p : ComplexRationalPoint C σ) : 0 < densityRatio C σ hSmooth A A' p := by
  have hp : (ch (cu p)) p ∈ (ch (cu p)).target :=
    (ch (cu p)).map_source (complexFibreLineFrameChart_mem_source C σ hSmooth O (cu p))
  exact div_pos (A'.positive _ _ hp) (A.positive _ _ hp)

theorem densityRatio_eq_comp (i : ComplexFibreLineFrameChartIndex C σ O)
    (q : ComplexRationalPoint C σ) (hq : q ∈ (ch i).source) :
    densityRatio C σ hSmooth A A' q = A'.weight i ((ch i) q) / A.weight i ((ch i) q) := by
  have h := densityRatio_chart C σ hSmooth A A' i ((ch i) q) ((ch i).map_source hq)
  rwa [(ch i).left_inv hq] at h

theorem densityRatio_continuous : Continuous (densityRatio C σ hSmooth A A') := by
  rw [continuous_iff_continuousAt]
  intro p
  let i := cu p
  have hp : p ∈ (ch i).source := complexFibreLineFrameChart_mem_source C σ hSmooth O i
  have hcont : ContinuousOn (fun z => A'.weight i z / A.weight i z) (ch i).target :=
    (A'.smooth i).continuousOn.div (A.smooth i).continuousOn
      (fun z hz => (A.positive i z hz).ne')
  have hc : ContinuousAt (fun q => A'.weight i ((ch i) q) / A.weight i ((ch i) q)) p :=
    (hcont.continuousAt ((ch i).open_target.mem_nhds ((ch i).map_source hp))).comp
      ((ch i).continuousAt hp)
  refine hc.congr ?_
  filter_upwards [(ch i).open_source.mem_nhds hp] with q hq
  exact (densityRatio_eq_comp C σ hSmooth A A' i q hq).symm

/-- `r` as a nonnegative real density. -/
def densityRatioNN (p : ComplexRationalPoint C σ) : ℝ≥0 :=
  ⟨densityRatio C σ hSmooth A A' p, (densityRatio_pos C σ hSmooth A A' p).le⟩

theorem densityRatioNN_measurable : Measurable (densityRatioNN C σ hSmooth A A') :=
  (Continuous.subtype_mk (densityRatio_continuous C σ hSmooth A A') _).measurable

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A
local notation "μ'" => complexFibreGlobalAreaMeasure C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A'

/-- **Change of area.** `μ_{A'} = r · μ_A`. -/
theorem densityRatio_measure :
    μ' = (μ).withDensity (fun p => (densityRatioNN C σ hSmooth A A' p : ℝ≥0∞)) := by
  classical
  have hr := densityRatioNN_measurable C σ hSmooth A A'
  refine Measure.ext_of_lintegral _ fun F hF => ?_
  rw [lintegral_withDensity_eq_lintegral_mul _ hr.coe_nnreal_ennreal hF,
    complexFibreGlobalAreaMeasure_lintegral C σ hSmooth O P A' F hF,
    complexFibreGlobalAreaMeasure_lintegral C σ hSmooth O P A
      ((fun x => (densityRatioNN C σ hSmooth A A' x : ℝ≥0∞)) * F)
      (hr.coe_nnreal_ennreal.mul hF)]
  refine Finset.sum_congr rfl fun i _ => lintegral_congr fun z => ?_
  by_cases hz : z ∈ (ch i.val).target
  · have hw := complexFibrePartitionChartWeight_nonneg C σ hSmooth O P i z
    have hA := A.positive i.val z hz
    have hratio : (densityRatioNN C σ hSmooth A A' ((ch i.val).symm z) : ℝ≥0∞) =
        ENNReal.ofReal (A'.weight i.val z / A.weight i.val z) := by
      rw [← densityRatio_chart C σ hSmooth A A' i.val z hz]
      exact (ENNReal.ofReal_eq_coe_nnreal _).symm
    simp only [Pi.mul_apply]
    rw [hratio, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg hw hA.le)]
    congr 2
    field_simp
  · have h0 : complexFibrePartitionChartWeight C σ hSmooth O P i z = 0 := by
      simp only [complexFibrePartitionChartWeight, if_neg hz]
    simp only [h0, zero_mul, ENNReal.ofReal_zero]

/-- Integrals against `μ_{A'}` are `r`-weighted integrals against `μ_A` (no integrability needed). -/
theorem densityRatio_integral (F : ComplexRationalPoint C σ → ℂ) :
    (∫ p, F p ∂μ') = ∫ p, (densityRatio C σ hSmooth A A' p : ℂ) * F p ∂μ := by
  rw [densityRatio_measure C σ hSmooth A A' P,
    integral_withDensity_eq_integral_smul (densityRatioNN_measurable C σ hSmooth A A')]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  change (densityRatioNN C σ hSmooth A A' p) • F p = _
  rw [NNReal.smul_def, Complex.real_smul]
  rfl

/-- The Faltings Laplacians of `A` and `A'` differ by the ratio: `LF_A t = r · LF_{A'} t`. -/
theorem densityRatio_faltingsLaplacian (t : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (p : ComplexRationalPoint C σ) :
    (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A t).val p =
      (densityRatio C σ hSmooth A A' p : ℂ) *
        (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A' t).val p := by
  let i := cu p
  have hp : p ∈ (ch i).source := complexFibreLineFrameChart_mem_source C σ hSmooth O i
  have hz := (ch i).map_source hp
  have h := complexFibreSmoothScalarFaltingsLaplacian_in_chart C σ hSmooth A t i _ hz
  have h' := complexFibreSmoothScalarFaltingsLaplacian_in_chart C σ hSmooth A' t i _ hz
  change (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A t).val ((ch i).symm ((ch i) p)) = _
    at h
  change (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A' t).val
    ((ch i).symm ((ch i) p)) = _ at h'
  rw [(ch i).left_inv hp] at h h'
  rw [h, h', densityRatio_eq_comp C σ hSmooth A A' i p hp]
  have hA : ((A.weight i ((ch i) p) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (A.positive i _ hz).ne'
  have hA' : ((A'.weight i ((ch i) p) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (A'.positive i _ hz).ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp

/-- Hence `LF_A t · μ_A = LF_{A'} t · μ_{A'}` against every function. -/
theorem densityRatio_laplacian_pairing (t : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (F : ComplexRationalPoint C σ → ℂ) :
    (∫ p, F p * (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A' t).val p ∂μ') =
      ∫ p, F p * (complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A t).val p ∂μ := by
  rw [densityRatio_integral C σ hSmooth A A' P]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  simp only
  rw [densityRatio_faltingsLaplacian C σ hSmooth A A' t p]
  ring

end ArithCoh.FaltingsTalk
