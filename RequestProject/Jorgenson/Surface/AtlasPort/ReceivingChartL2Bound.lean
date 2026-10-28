module

public import RequestProject.Jorgenson.Surface.AtlasPort.ReceivingOverlapCompact
public import RequestProject.Jorgenson.Surface.AtlasPort.CompactTransportL2
public import RequestProject.Jorgenson.Surface.AtlasPort.FiniteL2Coordinates

/-! A true L2 bound for each finite coordinate of the larger-cutoff global
receiving lift. Its compact set, multiplier and Jacobian are the original
geometric data; the input remains an arbitrary whole-plane compact test. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)

def complexFibreReceivingMultiplier (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) (x : ℂ) : ℂ :=
  (P.weight i ((complexFibreLineFrameChart 𝔛 i.val).symm x) : ℂ) *
    complexFibreLineFrameCoefficient 𝔛 i.val j.val x *
      (ζ (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
        (complexFibreLineFrameChart 𝔛 j.val)) x) : ℂ)

theorem complexFibreReceivingMultiplier_continuousOn (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) :
    ContinuousOn (complexFibreReceivingMultiplier 𝔛 P i j ζ)
      (complexFibreReceivingOverlapCompact 𝔛 P i j ζ) := by
  have hs := complexFibreReceivingOverlapCompact_subset_overlap 𝔛 P i j ζ
  exact ((Complex.continuous_ofReal.comp_continuousOn
    ((P.smooth i i.val).continuousOn.mono (fun _ hx => (hs hx).1))).mul
      ((complexFibreLineFrameCoefficient_analyticOnNhd 𝔛 i.val j.val).continuousOn.mono hs)).mul
    (Complex.continuous_ofReal.comp_continuousOn
      (ζ.contDiff.continuous.comp_continuousOn
        (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
          (complexFibreLineFrameChart 𝔛 j.val)).continuousOn.mono hs)))

theorem complexFibrePartitionCoefficientTest_receiving_apply (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ))
    (f : 𝓓((⊤ : Opens ℂ), ℂ)) (x : ℂ) :
    complexFibrePartitionCoefficientTest 𝔛 P i
      (complexFibreGlobalChartTestLift 𝔛 j.val ζ f) x =
      complexFibreReceivingMultiplier 𝔛 P i j ζ x *
        f (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
          (complexFibreLineFrameChart 𝔛 j.val)) x) := by
  by_cases hx : x ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · rw [complexFibrePartitionCoefficientTest_apply 𝔛 P i _ hx]
    simp only [complexFibreGlobalChartTestLift, LinearMap.comp_apply,
      complexFibreGlobalChartTestSection_apply, chartReceivingCutoffTestLinear_apply,
      complexFibreReceivingMultiplier, Complex.real_smul]
    ring
  · rw [complexFibrePartitionCoefficientTest_apply_of_notMem 𝔛 P i _ hx]
    have ho : x ∉ ((complexFibreLineFrameChart 𝔛 i.val).symm.trans
        (complexFibreLineFrameChart 𝔛 j.val)).source := fun h => hx h.1
    simp only [complexFibreReceivingMultiplier,
      complexFibreLineFrameCoefficient_eq_zero_off_overlap 𝔛 i.val j.val x ho,
      mul_zero, zero_mul]

theorem complexFibrePartitionCoefficientTest_receiving_zero_off (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ))
    (f : 𝓓((⊤ : Opens ℂ), ℂ)) {x : ℂ}
    (hx : x ∉ complexFibreReceivingOverlapCompact 𝔛 P i j ζ) :
    complexFibrePartitionCoefficientTest 𝔛 P i
      (complexFibreGlobalChartTestLift 𝔛 j.val ζ f) x = 0 := by
  rw [complexFibrePartitionCoefficientTest_receiving_apply 𝔛 P i j ζ f x]
  let φi := complexFibreLineFrameChart 𝔛 i.val
  let φj := complexFibreLineFrameChart 𝔛 j.val
  change (P.weight i (φi.symm x) : ℂ) *
      complexFibreLineFrameCoefficient 𝔛 i.val j.val x *
      (ζ ((φi.symm.trans φj) x) : ℂ) * f ((φi.symm.trans φj) x) = 0
  by_cases ho : x ∈ (φi.symm.trans φj).source
  · by_cases hw : P.weight i (φi.symm x) = 0
    · simp only [hw, Complex.ofReal_zero, zero_mul]
    · have hz : (φi.symm.trans φj) x ∉ tsupport ζ := fun h =>
        hx (mem_complexFibreReceivingOverlapCompact 𝔛 P i j ζ ho hw h)
      simp only [image_eq_zero_of_notMem_tsupport hz,
        Complex.ofReal_zero, mul_zero, zero_mul]
  · simp only [complexFibreLineFrameCoefficient_eq_zero_off_overlap 𝔛 i.val j.val x ho,
      mul_zero, zero_mul]

theorem exists_complexFibreReceivingCoordinate_norm_sq_bound (i j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) :
    ∃ B ≥ 0, ∀ f : 𝓓((⊤ : Opens ℂ), ℂ),
      ‖complexFibreFiniteL2Coordinates 𝔛 P
        (complexFibreGlobalChartTestLift 𝔛 j.val ζ f) i‖ ^ 2 ≤
          B * ‖chartTestL2 f‖ ^ 2 := by
  let S := complexFibreReceivingOverlapCompact 𝔛 P i j ζ
  have hS := complexFibreReceivingOverlapCompact_isCompact 𝔛 P i j ζ
  obtain ⟨B, hB, hb⟩ := exists_complexFibreCompactOverlap_multiplier_integral_bound 𝔛
    i.val j.val S hS (complexFibreReceivingOverlapCompact_subset_overlap 𝔛 P i j ζ)
    (complexFibreReceivingMultiplier 𝔛 P i j ζ)
    (complexFibreReceivingMultiplier_continuousOn 𝔛 P i j ζ)
  refine ⟨B, hB, ?_⟩
  intro f
  let q := complexFibrePartitionCoefficientTest 𝔛 P i
    (complexFibreGlobalChartTestLift 𝔛 j.val ζ f)
  change ‖chartTestL2 q‖ ^ 2 ≤ _
  rw [chartTestL2_norm_sq]
  calc
    _ = ∫ x in S, ‖q x‖ ^ 2 := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro x hx
      rw [complexFibrePartitionCoefficientTest_receiving_zero_off 𝔛 P i j ζ f hx,
        norm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ = ∫ x in S, ‖complexFibreReceivingMultiplier 𝔛 P i j ζ x *
        f (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
          (complexFibreLineFrameChart 𝔛 j.val)) x)‖ ^ 2 := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun x => congrArg (fun z : ℂ => ‖z‖ ^ 2)
        (complexFibrePartitionCoefficientTest_receiving_apply 𝔛 P i j ζ f x))
    _ ≤ _ := hb f

theorem exists_complexFibreReceivingCoordinates_norm_bound (j : P.frames)
    (ζ : 𝓓(complexFibreLineFrameTarget 𝔛 j.val, ℝ)) :
    ∃ B ≥ 0, ∀ f : 𝓓((⊤ : Opens ℂ), ℂ),
      ‖complexFibreFiniteL2Coordinates 𝔛 P
        (complexFibreGlobalChartTestLift 𝔛 j.val ζ f)‖ ≤ B * ‖chartTestL2 f‖ := by
  classical
  choose b hb hbound using fun i : P.frames =>
    exists_complexFibreReceivingCoordinate_norm_sq_bound 𝔛 P i j ζ
  refine ⟨∑ i, Real.sqrt (b i), Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _), ?_⟩
  intro f
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg
    (Finset.sum_nonneg (fun i _ => Real.sqrt_nonneg _)) (norm_nonneg _))).mpr
  intro i
  have hi : ‖complexFibreFiniteL2Coordinates 𝔛 P
      (complexFibreGlobalChartTestLift 𝔛 j.val ζ f) i‖ ≤ Real.sqrt (b i) * ‖chartTestL2 f‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt (hb i)]
    exact hbound i f
  exact hi.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ => Real.sqrt_nonneg (b k)) (Finset.mem_univ i)) (norm_nonneg _))

end ArithCoh.Archimedean.AtlasPort