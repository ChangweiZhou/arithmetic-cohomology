module

public import RequestProject.Archimedean.ComplexFibreReceivingOverlapCompact
public import RequestProject.Archimedean.ComplexFibreCompactTransportL2
public import RequestProject.Archimedean.ComplexFibreFiniteL2Coordinates

/-! A true L2 bound for each finite coordinate of the larger-cutoff global
receiving lift. Its compact set, multiplier and Jacobian are the original
geometric data; the input remains an arbitrary whole-plane compact test. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance receivingChartL2BoundPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)

def complexFibreReceivingMultiplier (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ)) (x : ℂ) : ℂ :=
  (P.weight i ((complexFibreLineFrameChart C σ hSmooth L i.val).symm x) : ℂ) *
    complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val x *
      (ζ (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j.val)) x) : ℂ)

theorem complexFibreReceivingMultiplier_continuousOn (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ)) :
    ContinuousOn (complexFibreReceivingMultiplier C σ hSmooth L P i j ζ)
      (complexFibreReceivingOverlapCompact C σ hSmooth L P i j ζ) := by
  have hs := complexFibreReceivingOverlapCompact_subset_overlap C σ hSmooth L P i j ζ
  exact ((Complex.continuous_ofReal.comp_continuousOn
    ((P.smooth i i.val).continuousOn.mono (fun _ hx => (hs hx).1))).mul
      ((complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L i.val j.val).continuousOn.mono hs)).mul
    (Complex.continuous_ofReal.comp_continuousOn
      (ζ.contDiff.continuous.comp_continuousOn
        (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j.val)).continuousOn.mono hs)))

theorem complexFibrePartitionCoefficientTest_receiving_apply (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
    (f : 𝓓((⊤ : Opens ℂ), ℂ)) (x : ℂ) :
    complexFibrePartitionCoefficientTest C σ hSmooth L P i
      (complexFibreGlobalChartTestLift C σ hSmooth L j.val ζ f) x =
      complexFibreReceivingMultiplier C σ hSmooth L P i j ζ x *
        f (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j.val)) x) := by
  by_cases hx : x ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · rw [complexFibrePartitionCoefficientTest_apply C σ hSmooth L P i _ hx]
    simp only [complexFibreGlobalChartTestLift, LinearMap.comp_apply,
      complexFibreGlobalChartTestSection_apply, chartReceivingCutoffTestLinear_apply,
      complexFibreReceivingMultiplier, Complex.real_smul]
    ring
  · rw [complexFibrePartitionCoefficientTest_apply_of_notMem C σ hSmooth L P i _ hx]
    have ho : x ∉ ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j.val)).source := fun h => hx h.1
    simp only [complexFibreReceivingMultiplier,
      complexFibreLineFrameCoefficient_eq_zero_off_overlap C σ hSmooth L i.val j.val x ho,
      mul_zero, zero_mul]

theorem complexFibrePartitionCoefficientTest_receiving_zero_off (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ))
    (f : 𝓓((⊤ : Opens ℂ), ℂ)) {x : ℂ}
    (hx : x ∉ complexFibreReceivingOverlapCompact C σ hSmooth L P i j ζ) :
    complexFibrePartitionCoefficientTest C σ hSmooth L P i
      (complexFibreGlobalChartTestLift C σ hSmooth L j.val ζ f) x = 0 := by
  rw [complexFibrePartitionCoefficientTest_receiving_apply C σ hSmooth L P i j ζ f x]
  let φi := complexFibreLineFrameChart C σ hSmooth L i.val
  let φj := complexFibreLineFrameChart C σ hSmooth L j.val
  change (P.weight i (φi.symm x) : ℂ) *
      complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val x *
      (ζ ((φi.symm.trans φj) x) : ℂ) * f ((φi.symm.trans φj) x) = 0
  by_cases ho : x ∈ (φi.symm.trans φj).source
  · by_cases hw : P.weight i (φi.symm x) = 0
    · simp only [hw, Complex.ofReal_zero, zero_mul]
    · have hz : (φi.symm.trans φj) x ∉ tsupport ζ := fun h =>
        hx (mem_complexFibreReceivingOverlapCompact C σ hSmooth L P i j ζ ho hw h)
      simp only [image_eq_zero_of_notMem_tsupport hz,
        Complex.ofReal_zero, mul_zero, zero_mul]
  · simp only [complexFibreLineFrameCoefficient_eq_zero_off_overlap C σ hSmooth L i.val j.val x ho,
      mul_zero, zero_mul]

theorem exists_complexFibreReceivingCoordinate_norm_sq_bound (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ)) :
    ∃ B ≥ 0, ∀ f : 𝓓((⊤ : Opens ℂ), ℂ),
      ‖complexFibreFiniteL2Coordinates C σ hSmooth L P
        (complexFibreGlobalChartTestLift C σ hSmooth L j.val ζ f) i‖ ^ 2 ≤
          B * ‖chartTestL2 f‖ ^ 2 := by
  let S := complexFibreReceivingOverlapCompact C σ hSmooth L P i j ζ
  have hS := complexFibreReceivingOverlapCompact_isCompact C σ hSmooth L P i j ζ
  obtain ⟨B, hB, hb⟩ := exists_complexFibreCompactOverlap_multiplier_integral_bound C σ hSmooth L
    i.val j.val S hS (complexFibreReceivingOverlapCompact_subset_overlap C σ hSmooth L P i j ζ)
    (complexFibreReceivingMultiplier C σ hSmooth L P i j ζ)
    (complexFibreReceivingMultiplier_continuousOn C σ hSmooth L P i j ζ)
  refine ⟨B, hB, ?_⟩
  intro f
  let q := complexFibrePartitionCoefficientTest C σ hSmooth L P i
    (complexFibreGlobalChartTestLift C σ hSmooth L j.val ζ f)
  change ‖chartTestL2 q‖ ^ 2 ≤ _
  rw [chartTestL2_norm_sq]
  calc
    _ = ∫ x in S, ‖q x‖ ^ 2 := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [complexFibrePartitionCoefficientTest_receiving_zero_off C σ hSmooth L P i j ζ f hx,
        norm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ = ∫ x in S, ‖complexFibreReceivingMultiplier C σ hSmooth L P i j ζ x *
        f (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j.val)) x)‖ ^ 2 := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => congrArg (fun z : ℂ => ‖z‖ ^ 2)
        (complexFibrePartitionCoefficientTest_receiving_apply C σ hSmooth L P i j ζ f x))
    _ ≤ _ := hb f

theorem exists_complexFibreReceivingCoordinates_norm_bound (j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℝ)) :
    ∃ B ≥ 0, ∀ f : 𝓓((⊤ : Opens ℂ), ℂ),
      ‖complexFibreFiniteL2Coordinates C σ hSmooth L P
        (complexFibreGlobalChartTestLift C σ hSmooth L j.val ζ f)‖ ≤ B * ‖chartTestL2 f‖ := by
  classical
  choose b hb hbound using fun i : P.frames =>
    exists_complexFibreReceivingCoordinate_norm_sq_bound C σ hSmooth L P i j ζ
  refine ⟨∑ i, Real.sqrt (b i), Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _), ?_⟩
  intro f
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg
    (Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)) (norm_nonneg _))).mpr
  intro i
  have hi : ‖complexFibreFiniteL2Coordinates C σ hSmooth L P
      (complexFibreGlobalChartTestLift C σ hSmooth L j.val ζ f) i‖ ≤ Real.sqrt (b i) * ‖chartTestL2 f‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (hb i)]
    exact hbound i f
  exact hi.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ => Real.sqrt_nonneg (b k)) (Finset.mem_univ i)) (norm_nonneg _))

end ArithCoh.Archimedean
