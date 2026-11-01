module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedFiniteFormNorms

/-!
# Bounded compact chart multipliers on the actual form completion

A fixed chart test supported in an actual partition compact multiplies the
original form coefficient. The full form transition and actual overlap
Jacobian derive its norm bound. Extension along the genuine dense smooth-form
embedding preserves the exact chart test, independently of representatives.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)

/-- A fixed compact chart test times the actual original form coefficient. -/
def complexFibreFormCutoffTest (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ))
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ) :=
  chartSupportedComplexCoefficientTest a
    (complexFibreLine01CoefficientRepresentative 𝔛
      (complexFibreOpenLineOneTopEquiv 𝔛 f) i.val)
    (complexFibreLine01CoefficientRepresentative_spec 𝔛
      (complexFibreOpenLineOneTopEquiv 𝔛 f) i.val).1

theorem complexFibreFormCutoffTest_apply (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ))
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target) :
    complexFibreFormCutoffTest 𝔛 P i a f z =
      a z * f.val i.val ⟨z, hz, mem_univ _⟩ 1 := by
  change a z * complexFibreLine01CoefficientRepresentative 𝔛
    (complexFibreOpenLineOneTopEquiv 𝔛 f) i.val z = _
  rw [(complexFibreLine01CoefficientRepresentative_spec 𝔛
    (complexFibreOpenLineOneTopEquiv 𝔛 f) i.val).2 ⟨z, hz⟩]
  rfl

theorem complexFibreFormCutoffTest_apply_of_notMem (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ))
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    {z : ℂ} (hz : z ∉ (complexFibreLineFrameChart 𝔛 i.val).target) :
    complexFibreFormCutoffTest 𝔛 P i a f z = 0 :=
  image_eq_zero_of_notMem_tsupport (fun ht => hz
    ((complexFibreFormCutoffTest 𝔛 P i a f).tsupport_subset ht))

/-- The smooth value uses the original coefficient, including its zero extension. -/
theorem complexFibreFormCutoffTest_eq_mul_original (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ))
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) (z : ℂ) :
    complexFibreFormCutoffTest 𝔛 P i a f z =
      a z * complexFibreOriginalFormCoefficient 𝔛 f i.val z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · rw [complexFibreFormCutoffTest_apply 𝔛 P i a f hz,
      complexFibreOriginalFormCoefficient, dif_pos hz]
  · rw [complexFibreFormCutoffTest_apply_of_notMem 𝔛 P i a f hz,
      complexFibreOriginalFormCoefficient, dif_neg hz, mul_zero]

theorem complexFibreFormCutoffTest_tsupport (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ))
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    tsupport (complexFibreFormCutoffTest 𝔛 P i a f) ⊆ tsupport a :=
  tsupport_mul_subset_left

def complexFibreFormCutoffTestLinear (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ)) :
    complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤ →ₗ[ℂ]
      𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ) where
  toFun := complexFibreFormCutoffTest 𝔛 P i a
  map_add' f g := by
    apply TestFunction.ext
    intro z
    change complexFibreFormCutoffTest 𝔛 P i a (f + g) z =
      complexFibreFormCutoffTest 𝔛 P i a f z +
        complexFibreFormCutoffTest 𝔛 P i a g z
    by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
    · rw [complexFibreFormCutoffTest_apply 𝔛 P i a (f + g) hz,
        complexFibreFormCutoffTest_apply 𝔛 P i a f hz,
        complexFibreFormCutoffTest_apply 𝔛 P i a g hz]
      exact mul_add _ _ _
    · rw [complexFibreFormCutoffTest_apply_of_notMem 𝔛 P i a (f + g) hz,
        complexFibreFormCutoffTest_apply_of_notMem 𝔛 P i a f hz,
        complexFibreFormCutoffTest_apply_of_notMem 𝔛 P i a g hz, add_zero]
  map_smul' c f := by
    apply TestFunction.ext
    intro z
    change complexFibreFormCutoffTest 𝔛 P i a (c • f) z =
      c • complexFibreFormCutoffTest 𝔛 P i a f z
    by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
    · rw [complexFibreFormCutoffTest_apply 𝔛 P i a (c • f) hz,
        complexFibreFormCutoffTest_apply 𝔛 P i a f hz]
      exact mul_left_comm _ _ _
    · rw [complexFibreFormCutoffTest_apply_of_notMem 𝔛 P i a (c • f) hz,
        complexFibreFormCutoffTest_apply_of_notMem 𝔛 P i a f hz, smul_zero]

def complexFibreFormCutoffMultiplier (i j : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ)) (z : ℂ) : ℂ :=
  a z *
    complexFibreFormFrameCoefficient 𝔛 i.val j.val z

theorem complexFibreFormCutoffMultiplier_continuousOn (i j : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ)) :
    ContinuousOn (complexFibreFormCutoffMultiplier 𝔛 P i j a)
      (complexFibrePartitionOverlapCompact 𝔛 P i j) :=
  a.contDiff.continuous.continuousOn.mul
    ((complexFibreFormFrameCoefficient_continuousOn 𝔛 i.val j.val).mono
      (complexFibrePartitionOverlapCompact_subset_overlap 𝔛 P i j))

def complexFibreFormCutoffTransport
    (i j : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ)) (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    (z : ℂ) : ℂ :=
  complexFibreFormCutoffMultiplier 𝔛 P i j a z *
    complexFibrePartitionFormTest 𝔛 P j f
      (((complexFibreLineFrameChart 𝔛 i.val).symm.trans
        (complexFibreLineFrameChart 𝔛 j.val)) z)

theorem complexFibreFormCutoffTransport_eq_zero_off
    (i j : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ))
    (ha : tsupport a ⊆ complexFibrePartitionChartCompact 𝔛 P i) (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    {z : ℂ} (hz : z ∉ complexFibrePartitionOverlapCompact 𝔛 P i j) :
    complexFibreFormCutoffTransport 𝔛 P i j a f z = 0 := by
  classical
  by_contra hn
  let φ := complexFibreLineFrameChart 𝔛
  have hparts := mul_ne_zero_iff.mp hn
  have hmult := mul_ne_zero_iff.mp hparts.1
  have hov : z ∈ ((φ i.val).symm.trans (φ j.val)).source := by
    by_contra h
    exact hmult.2 (complexFibreFormFrameCoefficient_eq_zero_off_overlap 𝔛
      i.val j.val z h)
  have hKi : z ∈ complexFibrePartitionChartCompact 𝔛 P i := by
    by_contra h
    exact h (ha (subset_tsupport _ (Function.mem_support.mpr hmult.1)))
  obtain ⟨p, hpi, hpz⟩ := hKi
  have hp : (φ i.val).symm z = p := by
    rw [← hpz, (φ i.val).left_inv (P.support i hpi)]
  have hpj : p ∈ (φ j.val).source := by
    have hpj' := hov.2
    change (φ i.val).symm z ∈ (φ j.val).source at hpj'
    simpa only [hp] using hpj'
  have hzj : (φ j.val) p ∈ (φ j.val).target := (φ j.val).map_source hpj
  have hu := hparts.2
  change complexFibrePartitionFormTest 𝔛 P j f
    ((φ j.val) ((φ i.val).symm z)) ≠ 0 at hu
  rw [hp, complexFibrePartitionFormTest_apply 𝔛 P j f hzj,
    (φ j.val).left_inv hpj] at hu
  have hwj : P.weight j p ≠ 0 := by
    intro hzero
    exact hu (by rw [hzero, zero_smul])
  exact hz ⟨p, ⟨hpi, subset_tsupport _ (Function.mem_support.mpr hwj)⟩, hpz⟩

theorem complexFibreFormCutoffTransport_norm_sq_integrable
    (i j : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ))
    (ha : tsupport a ⊆ complexFibrePartitionChartCompact 𝔛 P i) (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    Integrable (fun z => ‖complexFibreFormCutoffTransport 𝔛 P i j a f z‖ ^ 2) := by
  let S := complexFibrePartitionOverlapCompact 𝔛 P i j
  let T := (complexFibreLineFrameChart 𝔛 i.val).symm.trans
    (complexFibreLineFrameChart 𝔛 j.val)
  let u := complexFibrePartitionFormTest 𝔛 P j f
  let q := fun z => ‖complexFibreFormCutoffTransport 𝔛 P i j a f z‖ ^ 2
  have hS := complexFibrePartitionOverlapCompact_isCompact 𝔛 P i j
  have hsub := complexFibrePartitionOverlapCompact_subset_overlap 𝔛 P i j
  have hcont : ContinuousOn q S :=
    ((complexFibreFormCutoffMultiplier_continuousOn 𝔛 P i j a).mul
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
      rw [complexFibreFormCutoffTransport_eq_zero_off 𝔛 P i j a ha f hz,
        norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rwa [heq] at hi

theorem exists_complexFibreFormCutoffTransport_integral_bound (i j : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ))
    (ha : tsupport a ⊆ complexFibrePartitionChartCompact 𝔛 P i) :
    ∃ B ≥ 0, ∀ f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤,
      (∫ z : ℂ, ‖complexFibreFormCutoffTransport 𝔛 P i j a f z‖ ^ 2) ≤
        B * ‖complexFibreFiniteFormL2Coordinates 𝔛 P f j‖ ^ 2 := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibrePartitionOverlap_multiplier_integral_bound
    𝔛 P i j (complexFibreFormCutoffMultiplier 𝔛 P i j a)
    (complexFibreFormCutoffMultiplier_continuousOn 𝔛 P i j a)
  refine ⟨B, hB, ?_⟩
  intro f
  calc
    _ = ∫ z in complexFibrePartitionOverlapCompact 𝔛 P i j,
        ‖complexFibreFormCutoffTransport 𝔛 P i j a f z‖ ^ 2 := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [complexFibreFormCutoffTransport_eq_zero_off 𝔛 P i j a ha f hz,
        norm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ ≤ _ := hb (complexFibrePartitionFormTest 𝔛 P j f)

theorem complexFibreFormCutoffTest_reconstruct
    (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ))
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) (z : ℂ) :
    complexFibreFormCutoffTest 𝔛 P i a f z =
      ∑ j : P.frames, complexFibreFormCutoffTransport 𝔛 P i j a f z := by
  classical
  rw [complexFibreFormCutoffTest_eq_mul_original 𝔛 P i a f z]
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · rw [complexFibreOriginalFormCoefficient, dif_pos hz,
      complexFibreFiniteFormCoefficient_reconstruct 𝔛 P f i.val hz, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact (mul_assoc _ _ _).symm
  · have hroot : a z = 0 :=
      image_eq_zero_of_notMem_tsupport (fun ht => hz (a.tsupport_subset ht))
    simp only [complexFibreFormCutoffTransport,
      complexFibreFormCutoffMultiplier, hroot, zero_mul, Finset.sum_const_zero]

theorem complexFibreFormCutoffTest_norm_sq_le_sum
    (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ))
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) (z : ℂ) :
    ‖complexFibreFormCutoffTest 𝔛 P i a f z‖ ^ 2 ≤
      (Fintype.card P.frames : ℝ) *
        ∑ j : P.frames, ‖complexFibreFormCutoffTransport 𝔛 P i j a f z‖ ^ 2 := by
  classical
  rw [complexFibreFormCutoffTest_reconstruct 𝔛 P i a f z]
  calc
    _ ≤ (∑ j : P.frames, ‖complexFibreFormCutoffTransport 𝔛 P i j a f z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset P.frames)
        (fun j => ‖complexFibreFormCutoffTransport 𝔛 P i j a f z‖)
        (fun _ => (1 : ℝ))

set_option maxHeartbeats 800000 in
theorem exists_complexFibreFormCutoffTest_finite_bound
    (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ))
    (ha : tsupport a ⊆ complexFibrePartitionChartCompact 𝔛 P i) :
    ∃ B ≥ 0, ∀ f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤,
      ‖chartTestL2 (complexFibreFormCutoffTest 𝔛 P i a f)‖ ≤
        B * ‖complexFibreFiniteFormL2Coordinates 𝔛 P f‖ := by
  classical
  choose b hb hbound using (fun j : P.frames =>
    exists_complexFibreFormCutoffTransport_integral_bound 𝔛 P i j a ha)
  let N : ℝ := Fintype.card P.frames
  let M : ℝ := ∑ j, b j
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg (fun j _ => hb j)
  refine ⟨Real.sqrt (N * M), Real.sqrt_nonneg _, ?_⟩
  intro f
  let U := complexFibreFiniteFormL2Coordinates 𝔛 P f
  let e := complexFibreFormCutoffTest 𝔛 P i a f
  have he : Integrable (fun z : ℂ => ‖e z‖ ^ 2) :=
    (e.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (e.hasCompactSupport.comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp))
  have ht := fun j : P.frames =>
    complexFibreFormCutoffTransport_norm_sq_integrable 𝔛 P i j a ha f
  have hsum : Integrable (fun z : ℂ =>
      N * ∑ j : P.frames, ‖complexFibreFormCutoffTransport 𝔛 P i j a f z‖ ^ 2) :=
    (integrable_finset_sum _ (fun j _ => ht j)).const_mul N
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hN hM), chartTestL2_norm_sq]
  calc
    _ ≤ ∫ z : ℂ, N * ∑ j : P.frames,
        ‖complexFibreFormCutoffTransport 𝔛 P i j a f z‖ ^ 2 :=
      integral_mono he hsum (complexFibreFormCutoffTest_norm_sq_le_sum 𝔛 P i a f)
    _ = N * ∑ j : P.frames,
        ∫ z : ℂ, ‖complexFibreFormCutoffTransport 𝔛 P i j a f z‖ ^ 2 := by
      rw [integral_const_mul, integral_finset_sum _ (fun j _ => ht j)]
    _ ≤ N * ∑ j : P.frames, b j * ‖U j‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hbound j f)) hN
    _ ≤ N * ∑ j : P.frames, b j * ‖U‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm U j) 2) (hb j))) hN
    _ = _ := by rw [← Finset.sum_mul]; dsimp only [M]; ring

variable (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The finite reconstruction bound combines with the proved integrated upper
bound on the exact smooth embedding. No norm estimate is supplied as data. -/
theorem exists_complexFibreFormCutoffTest_integrated_bound (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ))
    (ha : tsupport a ⊆ complexFibrePartitionChartCompact 𝔛 P i) :
    ∃ B ≥ 0, ∀ f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤,
      ‖chartTestL2 (complexFibreFormCutoffTest 𝔛 P i a f)‖ ≤
        B * ‖complexFibreSmoothFormToL2 𝔛 P H f‖ := by
  obtain ⟨b, hb, hbound⟩ := exists_complexFibreFormCutoffTest_finite_bound 𝔛 P i a ha
  obtain ⟨c, hc, hupper⟩ :=
    exists_complexFibreFiniteFormL2_integrated_upper_bound 𝔛 P H
  refine ⟨b * c, mul_nonneg hb hc, ?_⟩
  intro f
  have hu : ‖complexFibreFiniteFormL2Coordinates 𝔛 P f‖ ≤
      c * ‖complexFibreSmoothFormToL2 𝔛 P H f‖ := by
    change _ ≤ c * ‖complexFibreFormL2Embedding 𝔛 P H
      (complexFibreFormEnergySectionOfSmooth 𝔛 P H f)‖
    rw [LinearIsometry.norm_map]
    simpa only [complexFibreFormEnergySectionEquiv, LinearEquiv.symm_apply_apply] using
      hupper (complexFibreFormEnergySectionOfSmooth 𝔛 P H f)
  calc
    _ ≤ b * ‖complexFibreFiniteFormL2Coordinates 𝔛 P f‖ := hbound f
    _ ≤ b * (c * ‖complexFibreSmoothFormToL2 𝔛 P H f‖) :=
      mul_le_mul_of_nonneg_left hu hb
    _ = _ := (mul_assoc _ _ _).symm

/-- The literal chart L2 value before completion. -/
def complexFibreFormCutoffL2Linear (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ)) :
    complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤ →ₗ[ℂ] ChartL2 :=
  (chartTestL2Linear (complexFibreLineFrameTarget 𝔛 i.val)).comp
    (complexFibreFormCutoffTestLinear 𝔛 P i a)

/-- The same original multiplier map on the actual pre-Hilbert energy carrier. -/
def complexFibreIntegratedFormCutoff (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ)) :
    ComplexFibreFormEnergySection 𝔛 P H →ₗ[ℂ] ChartL2 :=
  (complexFibreFormCutoffL2Linear 𝔛 P i a).comp
    (complexFibreFormEnergySectionEquiv 𝔛 P H).toLinearMap

/-- Extend the actual multiplier map along the genuine dense isometric embedding. -/
def complexFibreFormL2Cutoff (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ)) :
    ComplexFibreFormL2 𝔛 P H →L[ℂ] ChartL2 :=
  (complexFibreIntegratedFormCutoff 𝔛 P H i a).extendOfNorm
    (complexFibreFormL2Embedding 𝔛 P H).toLinearMap

/-- Exact values on the genuine energy carrier follow from the derived bound. -/
theorem complexFibreFormL2Cutoff_coe (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ))
    (ha : tsupport a ⊆ complexFibrePartitionChartCompact 𝔛 P i)
    (f : ComplexFibreFormEnergySection 𝔛 P H) :
    complexFibreFormL2Cutoff 𝔛 P H i a
      (complexFibreFormL2Embedding 𝔛 P H f) =
      chartTestL2 (complexFibreFormCutoffTest 𝔛 P i a
        (complexFibreFormEnergySectionEquiv 𝔛 P H f)) := by
  obtain ⟨B, _, hb⟩ := exists_complexFibreFormCutoffTest_integrated_bound 𝔛 P H i a ha
  apply LinearMap.extendOfNorm_eq (complexFibreFormL2Embedding_denseRange 𝔛 P H)
  refine ⟨B, fun g => ?_⟩
  change ‖chartTestL2 (complexFibreFormCutoffTest 𝔛 P i a
    (complexFibreFormEnergySectionEquiv 𝔛 P H g))‖ ≤
      B * ‖complexFibreFormL2Embedding 𝔛 P H g‖
  simpa only [complexFibreSmoothFormToL2, LinearMap.comp_apply,
    LinearIsometry.coe_toLinearMap, complexFibreFormEnergySectionEquiv,
    LinearEquiv.apply_symm_apply] using
      hb (complexFibreFormEnergySectionEquiv 𝔛 P H g)

/-- Exact smooth values; the compact support condition has been used to prove
the extension's bound rather than postulated as an operator estimate. -/
theorem complexFibreFormL2Cutoff_ofSmooth (i : P.frames)
    (a : 𝓓(complexFibreLineFrameTarget 𝔛 i.val, ℂ))
    (ha : tsupport a ⊆ complexFibrePartitionChartCompact 𝔛 P i)
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) :
    complexFibreFormL2Cutoff 𝔛 P H i a
      (complexFibreSmoothFormToL2 𝔛 P H f) =
      chartTestL2 (complexFibreFormCutoffTest 𝔛 P i a f) := by
  change complexFibreFormL2Cutoff 𝔛 P H i a
    (complexFibreFormL2Embedding 𝔛 P H
      (complexFibreFormEnergySectionOfSmooth 𝔛 P H f)) = _
  rw [complexFibreFormL2Cutoff_coe 𝔛 P H i a ha]
  simp only [complexFibreFormEnergySectionEquiv, LinearEquiv.symm_apply_apply]

end ArithCoh.Archimedean.AtlasPort