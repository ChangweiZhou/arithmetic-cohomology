import RequestProject.FaltingsTalk.DiskChartForm

/-! # Faltings talk §3, M4b: transport of Bergman-type areas to an embedded-disk coordinate

For a finite family `(ω_a)` of holomorphic one-forms, the area density `Σ_a |ω_a|² dx dy` is
written in the repo as the partition sum of chart integrals. `diskTransport` identifies it, against
any measurable `F ≥ 0` on `X_σ` vanishing off the disk, with the Lebesgue integral in the disk
coordinate:
  `Σ_k ∫ ρ_k Σ_a |ω_{a,k}|² F(φ_k⁻¹ z) dz = ∫_{|u|<1} Σ_a |ω_{a,ψ}(u)|² F(ψ⁻¹ u) du`.
Proof: in each chart, change variables along `φ_k ∘ ψ⁻¹` (`lintegral_image_holomorphic`; its
Jacobian `|(φ_k ψ⁻¹)'|²` turns `ω_k` into `ω_ψ`, `diskForm_eq`), then sum the partition weights.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter Metric
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Topology ENNReal

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K]
  {C : LCIProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve)}

local notation "C0" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Forms" =>
  ComplexFibreUnitCorrectedHolomorphicOneForms C.toProjectiveFlatRelativeCurve σ hSmooth

local instance diskChartMeasureTopology : TopologicalSpace Pt := complexRationalPointTopology C0 σ
local instance diskChartMeasureMeasurable : MeasurableSpace Pt := borel Pt
local instance diskChartMeasureBorel : BorelSpace Pt := ⟨rfl⟩

variable {ι : Type} [Fintype ι]

/-- The Bergman-type density `Σ_a |ω_a|²` in the disk coordinate. -/
def diskFormSq {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (ω : ι → Forms) (u : ℂ) : ℝ :=
  ∑ a, Complex.normSq (diskForm ψ (ω a) u)

theorem diskFormSq_continuousOn {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (ω : ι → Forms) :
    ContinuousOn (diskFormSq ψ ω) (ball 0 1) :=
  continuousOn_finset_sum _ fun a _ =>
    Complex.continuous_normSq.comp_continuousOn (diskForm_differentiableOn ψ (ω a)).continuousOn

/-- One chart of the transport. -/
theorem diskTransport_term (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (ω : ι → Forms) {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (F : Pt → ℝ≥0∞)
    (hF0 : ∀ p ∉ ψ.chart.source, F p = 0) (k : P.frames) :
    ∫⁻ z, ENNReal.ofReal (complexFibrePartitionChartWeight C0 σ hSmooth O P k z *
        ∑ a, Complex.normSq ((ω a).val k.val z)) *
          F ((complexFibreLineFrameChart C0 σ hSmooth O k.val).symm z) =
      ∫⁻ u in ball (0 : ℂ) 1, ENNReal.ofReal (P.weight k (ψ.chart.symm u)) *
        (ENNReal.ofReal (diskFormSq ψ ω u) * F (ψ.chart.symm u)) := by
  classical
  set φ := complexFibreLineFrameChart C0 σ hSmooth O k.val
  set e := diskTrans ψ k.val
  set H : ℂ → ℝ≥0∞ := fun z => ENNReal.ofReal (complexFibrePartitionChartWeight C0 σ hSmooth O P k z *
        ∑ a, Complex.normSq ((ω a).val k.val z)) * F (φ.symm z)
  have hsupp : Function.support H ⊆ e.target := by
    intro z hz
    have hz' : H z ≠ 0 := hz
    have ht : z ∈ φ.target := by
      by_contra ht
      apply hz'
      have h0 : complexFibrePartitionChartWeight C0 σ hSmooth O P k z = 0 := by
        unfold complexFibrePartitionChartWeight; exact if_neg ht
      simp only [H, h0, zero_mul, ENNReal.ofReal_zero]
    have hs : φ.symm z ∈ ψ.chart.source := by
      by_contra hs
      apply hz'
      simp only [H, hF0 _ hs, mul_zero]
    exact ⟨ht, hs⟩
  change ∫⁻ z, H z = _
  rw [← setLIntegral_eq_of_support_subset hsupp, ← e.image_source_eq_target,
    lintegral_image_holomorphic e.open_source.measurableSet
      (fun u hu => diskTrans_hasDerivAt ψ k.val hu) e.injOn H]
  have hpt : ∀ u ∈ e.source, ENNReal.ofReal (Complex.normSq (deriv e u)) * H (e u) =
      ENNReal.ofReal (P.weight k (ψ.chart.symm u)) *
        (ENNReal.ofReal (diskFormSq ψ ω u) * F (ψ.chart.symm u)) := by
    intro u hu
    have hsym : φ.symm (e u) = ψ.chart.symm u := diskTrans_symm_apply ψ k.val hu
    have het : e u ∈ φ.target := (e.map_source hu).1
    simp only [H]
    rw [hsym, complexFibrePartitionChartWeight_apply C0 σ hSmooth O P k het, hsym,
      ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Complex.normSq_nonneg _),
      ← ENNReal.ofReal_mul (P.nonneg k _)]
    congr 2
    simp only [diskFormSq, diskForm_eq ψ _ k.val hu, Complex.normSq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [setLIntegral_congr_fun e.open_source.measurableSet hpt,
    ← lintegral_indicator e.open_source.measurableSet,
    ← lintegral_indicator measurableSet_ball]
  congr 1
  funext u
  by_cases hu : u ∈ e.source
  · rw [indicator_of_mem hu, indicator_of_mem (diskTrans_source_subset ψ k.val hu)]
  · rw [indicator_of_notMem hu]
    by_cases hb : u ∈ ball (0 : ℂ) 1
    · rw [indicator_of_mem hb]
      have hnot : ψ.chart.symm u ∉ φ.source := fun h => hu ⟨by
        change u ∈ ψ.chart.target; rw [ψ.target_eq]; exact hb, h⟩
      have hw : P.weight k (ψ.chart.symm u) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hnot (P.support k h))
      rw [hw, ENNReal.ofReal_zero, zero_mul]
    · rw [indicator_of_notMem hb]

/-- **Transport to the disk coordinate.** -/
theorem diskTransport (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (ω : ι → Forms) {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (F : Pt → ℝ≥0∞)
    (hF : Measurable F) (hF0 : ∀ p ∉ ψ.chart.source, F p = 0) :
    ∑ k : P.frames, ∫⁻ z, ENNReal.ofReal (complexFibrePartitionChartWeight C0 σ hSmooth O P k z *
        ∑ a, Complex.normSq ((ω a).val k.val z)) *
          F ((complexFibreLineFrameChart C0 σ hSmooth O k.val).symm z) =
      ∫⁻ u in ball (0 : ℂ) 1, ENNReal.ofReal (diskFormSq ψ ω u) * F (ψ.chart.symm u) := by
  simp_rw [diskTransport_term P ω ψ F hF0]
  have hsymm : ContinuousOn ψ.chart.symm (ball (0 : ℂ) 1) := by
    rw [← ψ.target_eq]; exact ψ.chart.continuousOn_symm
  have hG : AEMeasurable (fun u => ENNReal.ofReal (diskFormSq ψ ω u) * F (ψ.chart.symm u))
      (volume.restrict (ball (0 : ℂ) 1)) :=
    ((ENNReal.continuous_ofReal.comp_continuousOn (diskFormSq_continuousOn ψ ω)).aemeasurable
      measurableSet_ball).mul (hF.comp_aemeasurable (hsymm.aemeasurable measurableSet_ball))
  have hsum := lintegral_finset_sum' (μ := volume.restrict (ball (0 : ℂ) 1)) Finset.univ
    (f := fun k u => ENNReal.ofReal (P.weight k (ψ.chart.symm u)) *
      (ENNReal.ofReal (diskFormSq ψ ω u) * F (ψ.chart.symm u))) (fun k _ =>
    ((ENNReal.continuous_ofReal.comp_continuousOn
      ((partitionWeight_continuous P k).comp_continuousOn hsymm)).aemeasurable
        measurableSet_ball).mul hG)
  rw [← hsum]
  refine setLIntegral_congr_fun measurableSet_ball fun u _ => ?_
  rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => P.nonneg k _), P.sum_one,
    ENNReal.ofReal_one, one_mul]

end ArithCoh.FaltingsTalk
