module

public import RequestProject.Archimedean.ComplexFibreFiniteCoefficientReconstruction
public import RequestProject.Archimedean.ComplexFibreFiniteOverlapTransport

/-!
# The partition error is bounded by the actual finite L2 coordinates

Reconstruct the original coefficient from its finite partitioned coefficients,
then apply the actual overlap Jacobian bound to every summand. The resulting
constant depends only on the constructed finite atlas and partition.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance partitionErrorBoundPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

def complexFibrePartitionErrorTransport
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i j : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (z : ℂ) : ℂ :=
  complexFibrePartitionErrorMultiplier C σ hSmooth L P i j z *
    complexFibrePartitionCoefficientTest C σ hSmooth L P j f
      (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j.val)) z)

theorem complexFibrePartitionErrorTransport_eq_zero_off
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i j : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    {z : ℂ} (hz : z ∉ complexFibrePartitionOverlapCompact C σ hSmooth L P i j) :
    complexFibrePartitionErrorTransport C σ hSmooth L P i j f z = 0 := by
  classical
  by_contra hn
  let φ := complexFibreLineFrameChart C σ hSmooth L
  have hparts := mul_ne_zero_iff.mp hn
  have hmult := mul_ne_zero_iff.mp hparts.1
  have hov : z ∈ ((φ i.val).symm.trans (φ j.val)).source := by
    by_contra h
    exact hmult.2 (complexFibreLineFrameCoefficient_eq_zero_off_overlap C σ hSmooth L
      i.val j.val z h)
  have hKi : z ∈ complexFibrePartitionChartCompact C σ hSmooth L P i := by
    apply complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i
    apply tsupport_comp_subset (by simp : ((0 : ℝ) : ℂ) = 0)
      (complexFibrePartitionChartWeight C σ hSmooth L P i)
    apply chartDbar_support _ (complexFibrePartitionComplexWeightTest C σ hSmooth L P i)
    exact subset_tsupport _ (Function.mem_support.mpr hmult.1)
  obtain ⟨p, hpi, hpz⟩ := hKi
  have hp : (φ i.val).symm z = p := by
    rw [← hpz, (φ i.val).left_inv (P.support i hpi)]
  have hpj : p ∈ (φ j.val).source := by
    have hpj' := hov.2
    change (φ i.val).symm z ∈ (φ j.val).source at hpj'
    simpa only [hp] using hpj'
  have hzj : (φ j.val) p ∈ (φ j.val).target := (φ j.val).map_source hpj
  have hu := hparts.2
  change complexFibrePartitionCoefficientTest C σ hSmooth L P j f
    ((φ j.val) ((φ i.val).symm z)) ≠ 0 at hu
  rw [hp, complexFibrePartitionCoefficientTest_apply C σ hSmooth L P j f hzj,
    (φ j.val).left_inv hpj] at hu
  have hwj : P.weight j p ≠ 0 := by
    intro hzero
    exact hu (by rw [hzero, zero_smul])
  exact hz ⟨p, ⟨hpi, subset_tsupport _ (Function.mem_support.mpr hwj)⟩, hpz⟩

theorem complexFibrePartitionErrorTransport_norm_sq_integrable
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i j : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    Integrable (fun z => ‖complexFibrePartitionErrorTransport C σ hSmooth L P i j f z‖ ^ 2) := by
  let S := complexFibrePartitionOverlapCompact C σ hSmooth L P i j
  let T := (complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j.val)
  let u := complexFibrePartitionCoefficientTest C σ hSmooth L P j f
  let q := fun z => ‖complexFibrePartitionErrorTransport C σ hSmooth L P i j f z‖ ^ 2
  have hS := complexFibrePartitionOverlapCompact_isCompact C σ hSmooth L P i j
  have hsub := complexFibrePartitionOverlapCompact_subset_overlap C σ hSmooth L P i j
  have hcont : ContinuousOn q S :=
    ((complexFibrePartitionErrorMultiplier_continuousOn C σ hSmooth L P i j).mul
      (u.contDiff.continuous.comp_continuousOn (T.continuousOn.mono hsub))).norm.pow 2
  have hi : Integrable (S.indicator q) (volume : Measure ℂ) :=
    (integrable_indicator_iff hS.isClosed.measurableSet).mpr
    (ContinuousOn.integrableOn_compact hS hcont)
  have heq : S.indicator q = q := by
    funext z
    by_cases hz : z ∈ S
    · exact indicator_of_mem hz q
    · rw [indicator_of_notMem hz]
      dsimp only [q]
      rw [complexFibrePartitionErrorTransport_eq_zero_off C σ hSmooth L P i j f hz,
        norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rwa [heq] at hi

theorem exists_complexFibrePartitionErrorTransport_integral_bound
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i j : P.frames) :
    ∃ B ≥ 0, ∀ f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤,
      (∫ z : ℂ, ‖complexFibrePartitionErrorTransport C σ hSmooth L P i j f z‖ ^ 2) ≤
        B * ‖complexFibreFiniteL2Coordinates C σ hSmooth L P f j‖ ^ 2 := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibrePartitionOverlap_error_integral_bound C σ hSmooth L P i j
  refine ⟨B, hB, ?_⟩
  intro f
  calc
    _ = ∫ z in complexFibrePartitionOverlapCompact C σ hSmooth L P i j,
        ‖complexFibrePartitionErrorTransport C σ hSmooth L P i j f z‖ ^ 2 := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [complexFibrePartitionErrorTransport_eq_zero_off C σ hSmooth L P i j f hz,
        norm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ ≤ _ := hb (complexFibrePartitionCoefficientTest C σ hSmooth L P j f)

theorem complexFibrePartitionDbarErrorTest_eq_sum_transport
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (z : ℂ) :
    complexFibrePartitionDbarErrorTest C σ hSmooth L P i f z =
      ∑ j : P.frames, complexFibrePartitionErrorTransport C σ hSmooth L P i j f z := by
  rw [complexFibrePartitionDbarErrorTest_reconstruct C σ hSmooth L P i f z]
  apply Finset.sum_congr rfl
  intro j _
  exact (mul_assoc _ _ _).symm

theorem complexFibrePartitionDbarErrorTest_norm_sq_le_sum
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (z : ℂ) :
    ‖complexFibrePartitionDbarErrorTest C σ hSmooth L P i f z‖ ^ 2 ≤
      (Fintype.card P.frames : ℝ) *
        ∑ j : P.frames, ‖complexFibrePartitionErrorTransport C σ hSmooth L P i j f z‖ ^ 2 := by
  classical
  rw [complexFibrePartitionDbarErrorTest_eq_sum_transport C σ hSmooth L P i f z]
  calc
    _ ≤ (∑ j : P.frames, ‖complexFibrePartitionErrorTransport C σ hSmooth L P i j f z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset P.frames)
        (fun j => ‖complexFibrePartitionErrorTransport C σ hSmooth L P i j f z‖)
        (fun _ => (1 : ℝ))

set_option maxHeartbeats 800000 in
theorem exists_complexFibrePartitionDbarError_component_bound
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) (i : P.frames) :
    ∃ B ≥ 0, ∀ f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤,
      ‖chartTestL2 (complexFibrePartitionDbarErrorTest C σ hSmooth L P i f)‖ ≤
        B * ‖complexFibreFiniteL2Coordinates C σ hSmooth L P f‖ := by
  classical
  choose b hb hbound using (fun j : P.frames =>
    exists_complexFibrePartitionErrorTransport_integral_bound C σ hSmooth L P i j)
  let N : ℝ := Fintype.card P.frames
  let M : ℝ := ∑ j, b j
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg (fun j _ => hb j)
  refine ⟨Real.sqrt (N * M), Real.sqrt_nonneg _, ?_⟩
  intro f
  let U := complexFibreFiniteL2Coordinates C σ hSmooth L P f
  let e := complexFibrePartitionDbarErrorTest C σ hSmooth L P i f
  have he : Integrable (fun z : ℂ => ‖e z‖ ^ 2) :=
    (e.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (e.hasCompactSupport.comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp))
  have ht := fun j : P.frames =>
    complexFibrePartitionErrorTransport_norm_sq_integrable C σ hSmooth L P i j f
  have hsum : Integrable (fun z : ℂ =>
      N * ∑ j : P.frames, ‖complexFibrePartitionErrorTransport C σ hSmooth L P i j f z‖ ^ 2) :=
    (integrable_finset_sum _ (fun j _ => ht j)).const_mul N
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hN hM), chartTestL2_norm_sq]
  calc
    _ ≤ ∫ z : ℂ, N * ∑ j : P.frames,
        ‖complexFibrePartitionErrorTransport C σ hSmooth L P i j f z‖ ^ 2 :=
      integral_mono he hsum (complexFibrePartitionDbarErrorTest_norm_sq_le_sum C σ hSmooth L P i f)
    _ = N * ∑ j : P.frames,
        ∫ z : ℂ, ‖complexFibrePartitionErrorTransport C σ hSmooth L P i j f z‖ ^ 2 := by
      rw [integral_const_mul, integral_finset_sum _ (fun j _ => ht j)]
    _ ≤ N * ∑ j : P.frames, b j * ‖U j‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hbound j f)) hN
    _ ≤ N * ∑ j : P.frames, b j * ‖U‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm U j) 2) (hb j))) hN
    _ = _ := by rw [← Finset.sum_mul]; dsimp only [M]; ring

/-- The actual zeroth-order Leibniz error is bounded by the accepted finite L2
coordinates. The bound is derived from reconstruction and overlap Jacobians. -/
theorem exists_complexFibrePartitionDbarError_finiteL2_bound
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L) :
    ∃ B ≥ 0, ∀ f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤,
      ‖(fun i : P.frames => chartTestL2 (complexFibrePartitionDbarErrorTest C σ hSmooth L P i f))‖ ≤
        B * ‖complexFibreFiniteL2Coordinates C σ hSmooth L P f‖ := by
  classical
  choose b hb hbound using (fun i : P.frames =>
    exists_complexFibrePartitionDbarError_component_bound C σ hSmooth L P i)
  have hsum : 0 ≤ ∑ i, b i := Finset.sum_nonneg (fun i _ => hb i)
  refine ⟨∑ i, b i, hsum, ?_⟩
  intro f
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hsum (norm_nonneg _))).mpr
  intro i
  exact (hbound i f).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)) (norm_nonneg _))

end ArithCoh.Archimedean
