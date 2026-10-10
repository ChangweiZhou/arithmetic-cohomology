module

public import RequestProject.Archimedean.ComplexFibreLinePairingChangeVariables
public import RequestProject.Archimedean.ComplexFibrePartitionChartSupport
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! New single-chart collapse of the original finite partition integral.
Actual chart transitions, their Jacobians and the original P.sum_one are
used. The density hypotheses are pointwise support/transport and individual
integrability, which the line and dbar receiving-test instances supply.
The conclusion is not an input. Fresh Lean validation is required. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance supportedDensityPartitionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- A density supported in one actual frame integrates there after summing
the original finite partition. No orthogonality of chart analysis is used. -/
theorem complexFibreSupportedDensity_partition_integral
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (j : ComplexFibreLineFrameChartIndex C σ L)
    (ρ : ComplexFibreLineFrameChartIndex C σ L → ℂ → ℂ)
    (hzero : ∀ i z, z ∉ (complexFibreLineFrameChart C σ hSmooth L i).target → ρ i z = 0)
    (hreceiving : ∀ i z, z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target →
      (complexFibreLineFrameChart C σ hSmooth L i).symm z ∉
        (complexFibreLineFrameChart C σ hSmooth L j).source → ρ i z = 0)
    (htransport : ∀ i z, z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)).source →
      ρ i z = (Complex.normSq (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) : ℂ) *
        ρ j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z))
    (hint : ∀ i : P.frames, Integrable (fun z : ℂ =>
      (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) * ρ i.val z)) :
    (∑ i : P.frames, ∫ z : ℂ,
      (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) * ρ i.val z) =
        ∫ z : ℂ, ρ j z := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let F : P.frames → ℂ → ℂ := fun i z => (P.weight i ((φ j).symm z) : ℂ) * ρ j z
  have hentry (i : P.frames) :
      Integrable (F i) ∧
        (∫ z : ℂ, (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) * ρ i.val z) =
          ∫ z : ℂ, F i z := by
    let T := (φ i.val).symm.trans (φ j)
    have hsrczero (z : ℂ) (hz : z ∉ T.source) :
        (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) * ρ i.val z = 0 := by
      by_cases hi : z ∈ (φ i.val).target
      · have hj : (φ i.val).symm z ∉ (φ j).source := fun hj => hz ⟨hi, hj⟩
        rw [hreceiving i.val z hi hj, mul_zero]
      · rw [complexFibrePartitionChartWeight, if_neg hi, Complex.ofReal_zero, zero_mul]
    have htgtzero (z : ℂ) (hz : z ∉ T.target) : F i z = 0 := by
      by_cases hj : z ∈ (φ j).target
      · have hw : P.weight i ((φ j).symm z) = 0 := by
          by_contra hw
          exact hz ⟨hj, P.support i (subset_tsupport _ (Function.mem_support.mpr hw))⟩
        simp only [F, hw, Complex.ofReal_zero, zero_mul]
      · simp only [F, hzero j z hj, mul_zero]
    have hpoint (z : ℂ) (hz : z ∈ T.source) :
        (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) * ρ i.val z =
          (Complex.normSq (deriv T z) : ℂ) * F i (T z) := by
      rw [complexFibrePartitionChartWeight_apply C σ hSmooth L P i hz.1,
        htransport i.val z hz]
      have hinv : (φ j).symm (T z) = (φ i.val).symm z := (φ j).left_inv hz.2
      dsimp only [F]
      rw [hinv]
      ring
    have hsrcint : IntegrableOn (fun z : ℂ =>
        (Complex.normSq (deriv T z) : ℂ) * F i (T z)) T.source := by
      apply (hint i).integrableOn.congr
      exact ae_restrict_of_forall_mem T.open_source.measurableSet (fun z hz => hpoint z hz)
    have hiff := complexFibreFrameTransition_complex_integrable_image_iff
      C σ hSmooth L i.val j T.source T.open_source.measurableSet (Subset.rfl) (F i)
    change IntegrableOn (F i) (T '' T.source) ↔ _ at hiff
    rw [T.image_source_eq_target] at hiff
    have htargetInt : IntegrableOn (F i) T.target := hiff.mpr hsrcint
    refine ⟨htargetInt.integrable_of_forall_notMem_eq_zero htgtzero, ?_⟩
    calc
      _ = ∫ z in T.source,
          (complexFibrePartitionChartWeight C σ hSmooth L P i z : ℂ) * ρ i.val z :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hsrczero).symm
      _ = ∫ z in T.source, (Complex.normSq (deriv T z) : ℂ) * F i (T z) :=
        setIntegral_congr_fun T.open_source.measurableSet hpoint
      _ = ∫ z in T.target, F i z := by
        have h := complexFibreFrameTransition_complex_integral_image
          C σ hSmooth L i.val j T.source T.open_source.measurableSet (Subset.rfl) (F i)
        change (∫ z in T '' T.source, F i z) = _ at h
        rw [T.image_source_eq_target] at h
        exact h.symm
      _ = ∫ z : ℂ, F i z := setIntegral_eq_integral_of_forall_compl_eq_zero htgtzero
  calc
    _ = ∑ i : P.frames, ∫ z : ℂ, F i z := Finset.sum_congr rfl (fun i _ => (hentry i).2)
    _ = ∫ z : ℂ, ∑ i : P.frames, F i z :=
      (integral_finset_sum _ (fun i _ => (hentry i).1)).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by
        simp only [F, ← Finset.sum_mul, ← Complex.ofReal_sum, P.sum_one,
          Complex.ofReal_one, one_mul]

end ArithCoh.Archimedean
