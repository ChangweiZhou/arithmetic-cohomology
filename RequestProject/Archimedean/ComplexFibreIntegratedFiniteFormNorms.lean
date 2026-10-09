module

public import RequestProject.Archimedean.ComplexFibreFiniteFormReconstruction
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The integrated one-form norm and actual finite form coordinates

Both estimates concern the literal partition-weighted coefficient map on the
actual smooth energy carrier. Compact positivity controls localization; finite
reconstruction and the actual chart Jacobians control the reverse inequality.
The target carries its finite sup norm, not a replacement Hilbert norm.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedFiniteFormNormsPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

theorem complexFibrePartitionFormTest_eq_weight_original
    (i : P.frames) (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (z : ℂ) :
    complexFibrePartitionFormTest C σ hSmooth L P i f z =
      complexFibrePartitionChartWeight C σ hSmooth L P i z •
        complexFibreOriginalFormCoefficient C σ hSmooth L f i.val z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · rw [complexFibrePartitionFormTest_apply C σ hSmooth L P i f hz,
      complexFibrePartitionChartWeight_apply C σ hSmooth L P i hz,
      complexFibreOriginalFormCoefficient, dif_pos hz]
  · rw [complexFibrePartitionFormTest_apply_of_notMem C σ hSmooth L P i f hz]
    simp only [complexFibrePartitionChartWeight, if_neg hz, zero_smul]

/-- The positive density lower bound is proved on the actual compact carrier;
no lower bound for the vanishing partition weight is required. -/
theorem exists_complexFibreFormMetric_patch_lower (i : P.frames) :
    ∃ δ > 0, ∀ z ∈ complexFibrePartitionChartCompact C σ hSmooth L P i,
      δ ≤ H.weight i.val z := by
  have hsub := complexFibrePartitionChartCompact_subset C σ hSmooth L P i
  exact (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i).exists_forall_le'
    ((H.smooth i.val).continuousOn.mono hsub)
    (fun z hz => H.positive i.val z (hsub hz))

theorem exists_complexFibreFiniteFormL2_component_integrated_bound (i : P.frames) :
    ∃ B ≥ 0, ∀ f : ComplexFibreFormEnergySection C σ hSmooth L P H,
      ‖complexFibreFiniteFormL2Coordinates C σ hSmooth L P
        (complexFibreFormEnergySectionEquiv C σ hSmooth L P H f) i‖ ≤ B * ‖f‖ := by
  classical
  obtain ⟨δ, hδ, hlower⟩ := exists_complexFibreFormMetric_patch_lower C σ hSmooth L P H i
  refine ⟨Real.sqrt (1 / δ), Real.sqrt_nonneg _, ?_⟩
  intro f
  let s := complexFibreFormEnergySectionEquiv C σ hSmooth L P H f
  let u := complexFibrePartitionFormTest C σ hSmooth L P i s
  have hratio : 0 ≤ 1 / δ := le_of_lt (one_div_pos.mpr hδ)
  have hu : Integrable (fun z : ℂ => ‖u z‖ ^ 2) :=
    (u.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (u.hasCompactSupport.comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp))
  have hd := complexFibreSupportedFormEnergyDensity_integrable C σ hSmooth L P H s i
  have hpoint : ∀ z : ℂ, ‖u z‖ ^ 2 ≤ (1 / δ) *
      complexFibreSupportedFormEnergyDensity C σ hSmooth L P H s i z := by
    intro z
    by_cases hz : z ∈ complexFibrePartitionChartCompact C σ hSmooth L P i
    · let χ := complexFibrePartitionChartWeight C σ hSmooth L P i z
      have hχ : 0 ≤ χ := complexFibrePartitionChartWeight_nonneg C σ hSmooth L P i z
      have hχone : χ ≤ 1 := complexFibrePartitionChartWeight_le_one C σ hSmooth L P i z
      have hweight : χ ^ 2 ≤ (1 / δ) * (χ * (H.weight i.val z)) := by
        calc
          χ ^ 2 ≤ χ := by nlinarith
          _ = (1 / δ) * (χ * δ) := by field_simp [hδ.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hlower z hz) hχ) hratio
      change ‖complexFibrePartitionFormTest C σ hSmooth L P i s z‖ ^ 2 ≤ _
      rw [complexFibrePartitionFormTest_eq_weight_original C σ hSmooth L P i s z,
        norm_smul, Real.norm_of_nonneg hχ, mul_pow]
      calc
        _ ≤ ((1 / δ) * (χ * (H.weight i.val z))) *
            ‖complexFibreOriginalFormCoefficient C σ hSmooth L s i.val z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hweight (sq_nonneg _)
        _ = _ := by
          simp only [complexFibreSupportedFormEnergyDensity,
            Complex.normSq_eq_norm_sq]
          dsimp only [χ]
          ring
    · have hztest : u z = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hz (complexFibrePartitionFormTest_tsupport C σ hSmooth L P i s ht))
      rw [hztest, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg hratio
        (complexFibreSupportedFormEnergyDensity_nonneg C σ hSmooth L P H s i z)
  have hselected : (∫ z, complexFibreSupportedFormEnergyDensity C σ hSmooth L P H s i z) ≤
      complexFibreIntegratedFormEnergy C σ hSmooth L P H s := by
    unfold complexFibreIntegratedFormEnergy
    exact Finset.single_le_sum
      (f := fun j : P.frames => ∫ z : ℂ,
        complexFibreSupportedFormEnergyDensity C σ hSmooth L P H s j z)
      (fun j _ => integral_nonneg
        (complexFibreSupportedFormEnergyDensity_nonneg C σ hSmooth L P H s j))
      (Finset.mem_univ i)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hratio, complexFibreFormEnergySection_norm_sq]
  change ‖chartTestL2 u‖ ^ 2 ≤ (1 / δ) * complexFibreIntegratedFormEnergy C σ hSmooth L P H s
  rw [chartTestL2_norm_sq]
  calc
    _ ≤ ∫ z, (1 / δ) * complexFibreSupportedFormEnergyDensity C σ hSmooth L P H s i z :=
      integral_mono hu (hd.const_mul _) hpoint
    _ = (1 / δ) * ∫ z, complexFibreSupportedFormEnergyDensity C σ hSmooth L P H s i z :=
      integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hselected hratio

/-- The exact finite coordinate map is bounded for the actual integrated norm. -/
theorem exists_complexFibreFiniteFormL2_integrated_upper_bound :
    ∃ B ≥ 0, ∀ f : ComplexFibreFormEnergySection C σ hSmooth L P H,
      ‖complexFibreFiniteFormL2Coordinates C σ hSmooth L P
        (complexFibreFormEnergySectionEquiv C σ hSmooth L P H f)‖ ≤ B * ‖f‖ := by
  classical
  choose b hb hbound using (fun i : P.frames =>
    exists_complexFibreFiniteFormL2_component_integrated_bound C σ hSmooth L P H i)
  have hsum : 0 ≤ ∑ i, b i := Finset.sum_nonneg (fun i _ => hb i)
  refine ⟨∑ i, b i, hsum, ?_⟩
  intro f
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hsum (norm_nonneg _))).mpr
  intro i
  exact (hbound i f).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)) (norm_nonneg _))

/-- A literal square root of the actual supported Hermitian form weight. -/
def complexFibreIntegratedFormWeightRoot (i : P.frames) (z : ℂ) : ℂ :=
  (Real.sqrt (complexFibrePartitionChartWeight C σ hSmooth L P i z *
    (H.weight i.val z)) : ℂ)

theorem complexFibreIntegratedFormWeightRoot_continuous (i : P.frames) :
    Continuous (complexFibreIntegratedFormWeightRoot C σ hSmooth L P H i) :=
  Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (chartSupportedRealProduct_continuous
      (Ω := complexFibreLineFrameTarget C σ hSmooth L i.val)
      (complexFibrePartitionChartWeight_contDiff C σ hSmooth L P i).continuous
      ((complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i).trans
        (complexFibrePartitionChartCompact_subset C σ hSmooth L P i))
      (H.smooth i.val).continuousOn))

theorem complexFibreIntegratedFormWeightRoot_eq_zero_off
    (i : P.frames) {z : ℂ}
    (hz : z ∉ complexFibrePartitionChartCompact C σ hSmooth L P i) :
    complexFibreIntegratedFormWeightRoot C σ hSmooth L P H i z = 0 := by
  have hw : complexFibrePartitionChartWeight C σ hSmooth L P i z = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun ht => hz (complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i ht))
  simp only [complexFibreIntegratedFormWeightRoot, hw, zero_mul, Real.sqrt_zero, Complex.ofReal_zero]

theorem complexFibreIntegratedFormWeightRoot_energy
    (i : P.frames) (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) (z : ℂ) :
    ‖complexFibreIntegratedFormWeightRoot C σ hSmooth L P H i z *
      complexFibreOriginalFormCoefficient C σ hSmooth L f i.val z‖ ^ 2 =
      complexFibreSupportedFormEnergyDensity C σ hSmooth L P H f i z := by
  classical
  have hq : 0 ≤ complexFibrePartitionChartWeight C σ hSmooth L P i z *
      (H.weight i.val z) := by
    by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
    · exact mul_nonneg (complexFibrePartitionChartWeight_nonneg C σ hSmooth L P i z)
        (H.positive i.val z hz).le
    · simp only [complexFibrePartitionChartWeight, if_neg hz, zero_mul, le_refl]
  rw [norm_mul, mul_pow, complexFibreIntegratedFormWeightRoot, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hq]
  simp only [complexFibreSupportedFormEnergyDensity,
    Complex.normSq_eq_norm_sq]
  ring

def complexFibreIntegratedFormCoefficientMultiplier (i j : P.frames) (z : ℂ) : ℂ :=
  complexFibreIntegratedFormWeightRoot C σ hSmooth L P H i z *
    complexFibreFormFrameCoefficient C σ hSmooth L i.val j.val z

theorem complexFibreIntegratedFormCoefficientMultiplier_continuousOn (i j : P.frames) :
    ContinuousOn (complexFibreIntegratedFormCoefficientMultiplier C σ hSmooth L P H i j)
      (complexFibrePartitionOverlapCompact C σ hSmooth L P i j) :=
  (complexFibreIntegratedFormWeightRoot_continuous C σ hSmooth L P H i).continuousOn.mul
    ((complexFibreFormFrameCoefficient_continuousOn C σ hSmooth L i.val j.val).mono
      (complexFibrePartitionOverlapCompact_subset_overlap C σ hSmooth L P i j))

def complexFibreIntegratedFormCoefficientTransport
    (i j : P.frames) (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (z : ℂ) : ℂ :=
  complexFibreIntegratedFormCoefficientMultiplier C σ hSmooth L P H i j z *
    complexFibrePartitionFormTest C σ hSmooth L P j f
      (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j.val)) z)

theorem complexFibreIntegratedFormCoefficientTransport_eq_zero_off
    (i j : P.frames) (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    {z : ℂ} (hz : z ∉ complexFibrePartitionOverlapCompact C σ hSmooth L P i j) :
    complexFibreIntegratedFormCoefficientTransport C σ hSmooth L P H i j f z = 0 := by
  classical
  by_contra hn
  let φ := complexFibreLineFrameChart C σ hSmooth L
  have hparts := mul_ne_zero_iff.mp hn
  have hmult := mul_ne_zero_iff.mp hparts.1
  have hov : z ∈ ((φ i.val).symm.trans (φ j.val)).source := by
    by_contra h
    exact hmult.2 (complexFibreFormFrameCoefficient_eq_zero_off_overlap C σ hSmooth L
      i.val j.val z h)
  have hKi : z ∈ complexFibrePartitionChartCompact C σ hSmooth L P i := by
    by_contra h
    exact hmult.1 (complexFibreIntegratedFormWeightRoot_eq_zero_off C σ hSmooth L P H i h)
  obtain ⟨p, hpi, hpz⟩ := hKi
  have hp : (φ i.val).symm z = p := by
    rw [← hpz, (φ i.val).left_inv (P.support i hpi)]
  have hpj : p ∈ (φ j.val).source := by
    have hpj' := hov.2
    change (φ i.val).symm z ∈ (φ j.val).source at hpj'
    simpa only [hp] using hpj'
  have hzj : (φ j.val) p ∈ (φ j.val).target := (φ j.val).map_source hpj
  have hu := hparts.2
  change complexFibrePartitionFormTest C σ hSmooth L P j f
    ((φ j.val) ((φ i.val).symm z)) ≠ 0 at hu
  rw [hp, complexFibrePartitionFormTest_apply C σ hSmooth L P j f hzj,
    (φ j.val).left_inv hpj] at hu
  have hwj : P.weight j p ≠ 0 := by
    intro hzero
    exact hu (by rw [hzero, zero_smul])
  exact hz ⟨p, ⟨hpi, subset_tsupport _ (Function.mem_support.mpr hwj)⟩, hpz⟩

theorem complexFibreIntegratedFormCoefficientTransport_norm_sq_integrable
    (i j : P.frames) (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    Integrable (fun z => ‖complexFibreIntegratedFormCoefficientTransport C σ hSmooth L P H i j f z‖ ^ 2) := by
  let S := complexFibrePartitionOverlapCompact C σ hSmooth L P i j
  let T := (complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j.val)
  let u := complexFibrePartitionFormTest C σ hSmooth L P j f
  let q := fun z => ‖complexFibreIntegratedFormCoefficientTransport C σ hSmooth L P H i j f z‖ ^ 2
  have hS := complexFibrePartitionOverlapCompact_isCompact C σ hSmooth L P i j
  have hsub := complexFibrePartitionOverlapCompact_subset_overlap C σ hSmooth L P i j
  have hcont : ContinuousOn q S :=
    ((complexFibreIntegratedFormCoefficientMultiplier_continuousOn C σ hSmooth L P H i j).mul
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
      rw [complexFibreIntegratedFormCoefficientTransport_eq_zero_off C σ hSmooth L P H i j f hz,
        norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rwa [heq] at hi

theorem exists_complexFibreIntegratedFormCoefficientTransport_integral_bound (i j : P.frames) :
    ∃ B ≥ 0, ∀ f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤,
      (∫ z : ℂ, ‖complexFibreIntegratedFormCoefficientTransport C σ hSmooth L P H i j f z‖ ^ 2) ≤
        B * ‖complexFibreFiniteFormL2Coordinates C σ hSmooth L P f j‖ ^ 2 := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibrePartitionOverlap_multiplier_integral_bound
    C σ hSmooth L P i j (complexFibreIntegratedFormCoefficientMultiplier C σ hSmooth L P H i j)
    (complexFibreIntegratedFormCoefficientMultiplier_continuousOn C σ hSmooth L P H i j)
  refine ⟨B, hB, ?_⟩
  intro f
  calc
    _ = ∫ z in complexFibrePartitionOverlapCompact C σ hSmooth L P i j,
        ‖complexFibreIntegratedFormCoefficientTransport C σ hSmooth L P H i j f z‖ ^ 2 := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [complexFibreIntegratedFormCoefficientTransport_eq_zero_off C σ hSmooth L P H i j f hz,
        norm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ ≤ _ := hb (complexFibrePartitionFormTest C σ hSmooth L P j f)

theorem complexFibreIntegratedFormCoefficient_reconstruct
    (i : P.frames) (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) (z : ℂ) :
    complexFibreIntegratedFormWeightRoot C σ hSmooth L P H i z *
        complexFibreOriginalFormCoefficient C σ hSmooth L f i.val z =
      ∑ j : P.frames, complexFibreIntegratedFormCoefficientTransport C σ hSmooth L P H i j f z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · rw [complexFibreOriginalFormCoefficient, dif_pos hz,
      complexFibreFiniteFormCoefficient_reconstruct C σ hSmooth L P f i.val hz, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact (mul_assoc _ _ _).symm
  · have hroot : complexFibreIntegratedFormWeightRoot C σ hSmooth L P H i z = 0 :=
      complexFibreIntegratedFormWeightRoot_eq_zero_off C σ hSmooth L P H i
        (fun ht => hz (complexFibrePartitionChartCompact_subset C σ hSmooth L P i ht))
    simp only [complexFibreIntegratedFormCoefficientTransport,
      complexFibreIntegratedFormCoefficientMultiplier, hroot, zero_mul, Finset.sum_const_zero]

theorem complexFibreSupportedFormEnergyDensity_le_sum_transport
    (i : P.frames) (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) (z : ℂ) :
    complexFibreSupportedFormEnergyDensity C σ hSmooth L P H f i z ≤
      (Fintype.card P.frames : ℝ) *
        ∑ j : P.frames, ‖complexFibreIntegratedFormCoefficientTransport C σ hSmooth L P H i j f z‖ ^ 2 := by
  classical
  rw [← complexFibreIntegratedFormWeightRoot_energy C σ hSmooth L P H i f z,
    complexFibreIntegratedFormCoefficient_reconstruct C σ hSmooth L P H i f z]
  calc
    _ ≤ (∑ j : P.frames, ‖complexFibreIntegratedFormCoefficientTransport C σ hSmooth L P H i j f z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset P.frames)
        (fun j => ‖complexFibreIntegratedFormCoefficientTransport C σ hSmooth L P H i j f z‖)
        (fun _ => (1 : ℝ))

theorem exists_complexFibreIntegratedFormEnergy_component_finite_bound (i : P.frames) :
    ∃ B ≥ 0, ∀ f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤,
      (∫ z, complexFibreSupportedFormEnergyDensity C σ hSmooth L P H f i z) ≤
        B * ‖complexFibreFiniteFormL2Coordinates C σ hSmooth L P f‖ ^ 2 := by
  classical
  choose b hb hbound using (fun j : P.frames =>
    exists_complexFibreIntegratedFormCoefficientTransport_integral_bound C σ hSmooth L P H i j)
  let N : ℝ := Fintype.card P.frames
  let M : ℝ := ∑ j, b j
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg (fun j _ => hb j)
  refine ⟨N * M, mul_nonneg hN hM, ?_⟩
  intro f
  let U := complexFibreFiniteFormL2Coordinates C σ hSmooth L P f
  have ht := fun j : P.frames =>
    complexFibreIntegratedFormCoefficientTransport_norm_sq_integrable C σ hSmooth L P H i j f
  have hsum : Integrable (fun z : ℂ => N *
      ∑ j : P.frames, ‖complexFibreIntegratedFormCoefficientTransport C σ hSmooth L P H i j f z‖ ^ 2) :=
    (integrable_finset_sum _ (fun j _ => ht j)).const_mul N
  calc
    _ ≤ ∫ z : ℂ, N * ∑ j : P.frames,
        ‖complexFibreIntegratedFormCoefficientTransport C σ hSmooth L P H i j f z‖ ^ 2 :=
      integral_mono (complexFibreSupportedFormEnergyDensity_integrable C σ hSmooth L P H f i)
        hsum (complexFibreSupportedFormEnergyDensity_le_sum_transport C σ hSmooth L P H i f)
    _ = N * ∑ j : P.frames,
        ∫ z : ℂ, ‖complexFibreIntegratedFormCoefficientTransport C σ hSmooth L P H i j f z‖ ^ 2 := by
      rw [integral_const_mul, integral_finset_sum _ (fun j _ => ht j)]
    _ ≤ N * ∑ j : P.frames, b j * ‖U j‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => hbound j f)) hN
    _ ≤ N * ∑ j : P.frames, b j * ‖U‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm U j) 2) (hb j))) hN
    _ = _ := by rw [← Finset.sum_mul]; dsimp only [M]; ring

/-- The reverse bound follows from finite reconstruction in the original
frames and actual Jacobian transport, not from an assumed norm equivalence. -/
theorem exists_complexFibreFiniteFormL2_integrated_lower_bound :
    ∃ B ≥ 0, ∀ f : ComplexFibreFormEnergySection C σ hSmooth L P H,
      ‖f‖ ≤ B * ‖complexFibreFiniteFormL2Coordinates C σ hSmooth L P
        (complexFibreFormEnergySectionEquiv C σ hSmooth L P H f)‖ := by
  classical
  choose b hb hbound using (fun i : P.frames =>
    exists_complexFibreIntegratedFormEnergy_component_finite_bound C σ hSmooth L P H i)
  have hsum : 0 ≤ ∑ i, b i := Finset.sum_nonneg (fun i _ => hb i)
  refine ⟨Real.sqrt (∑ i, b i), Real.sqrt_nonneg _, ?_⟩
  intro f
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hsum, complexFibreFormEnergySection_norm_sq]
  change (∑ i, ∫ z, complexFibreSupportedFormEnergyDensity C σ hSmooth L P H
    (complexFibreFormEnergySectionEquiv C σ hSmooth L P H f) i z) ≤ _
  calc
    _ ≤ ∑ i, b i * ‖complexFibreFiniteFormL2Coordinates C σ hSmooth L P
        (complexFibreFormEnergySectionEquiv C σ hSmooth L P H f)‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => hbound i _)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Two positive constants compare exactly the genuine integrated smooth
carrier with its accepted finite sup-norm coefficient map. -/
theorem exists_complexFibreIntegratedFiniteForm_two_sided_bounds :
    ∃ a > 0, ∃ b > 0, ∀ f : ComplexFibreFormEnergySection C σ hSmooth L P H,
      a * ‖f‖ ≤ ‖complexFibreFiniteFormL2Coordinates C σ hSmooth L P
        (complexFibreFormEnergySectionEquiv C σ hSmooth L P H f)‖ ∧
      ‖complexFibreFiniteFormL2Coordinates C σ hSmooth L P
        (complexFibreFormEnergySectionEquiv C σ hSmooth L P H f)‖ ≤ b * ‖f‖ := by
  obtain ⟨u, hu, hupper⟩ := exists_complexFibreFiniteFormL2_integrated_upper_bound C σ hSmooth L P H
  obtain ⟨l, hl, hlower⟩ := exists_complexFibreFiniteFormL2_integrated_lower_bound C σ hSmooth L P H
  have hlp : 0 < l + 1 := by linarith
  refine ⟨1 / (l + 1), one_div_pos.mpr hlp, u + 1, by linarith, ?_⟩
  intro f
  constructor
  · have hb := (hlower f).trans (mul_le_mul_of_nonneg_right
      (show l ≤ l + 1 by linarith) (norm_nonneg _))
    calc
      _ ≤ (1 / (l + 1)) * ((l + 1) * ‖complexFibreFiniteFormL2Coordinates C σ hSmooth L P
          (complexFibreFormEnergySectionEquiv C σ hSmooth L P H f)‖) :=
        mul_le_mul_of_nonneg_left hb (le_of_lt (one_div_pos.mpr hlp))
      _ = _ := by field_simp [hlp.ne']
  · exact (hupper f).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- The specific map whose norm comparison was proved above. -/
def complexFibreIntegratedFiniteFormCoordinates :
    ComplexFibreFormEnergySection C σ hSmooth L P H →ₗ[ℂ] (P.frames → ChartL2) :=
  (complexFibreFiniteFormL2Coordinates C σ hSmooth L P).comp
    (complexFibreFormEnergySectionEquiv C σ hSmooth L P H).toLinearMap

/-- Continuous extension of that exact coordinate map to the actual Hilbert
completion. The finite target retains its usual sup norm. -/
def complexFibreFormL2FiniteCoordinates :
    ComplexFibreFormL2 C σ hSmooth L P H →L[ℂ] (P.frames → ChartL2) :=
  (complexFibreIntegratedFiniteFormCoordinates C σ hSmooth L P H).extendOfNorm
    (complexFibreFormL2Embedding C σ hSmooth L P H).toLinearMap

theorem complexFibreFormL2FiniteCoordinates_coe
    (f : ComplexFibreFormEnergySection C σ hSmooth L P H) :
    complexFibreFormL2FiniteCoordinates C σ hSmooth L P H
      (complexFibreFormL2Embedding C σ hSmooth L P H f) =
      complexFibreFiniteFormL2Coordinates C σ hSmooth L P
        (complexFibreFormEnergySectionEquiv C σ hSmooth L P H f) := by
  obtain ⟨B, _, hb⟩ := exists_complexFibreFiniteFormL2_integrated_upper_bound C σ hSmooth L P H
  apply LinearMap.extendOfNorm_eq (complexFibreFormL2Embedding_denseRange C σ hSmooth L P H)
  refine ⟨B, fun f => ?_⟩
  change ‖complexFibreFiniteFormL2Coordinates C σ hSmooth L P
      (complexFibreFormEnergySectionEquiv C σ hSmooth L P H f)‖ ≤
    B * ‖complexFibreFormL2Embedding C σ hSmooth L P H f‖
  rw [LinearIsometry.norm_map]
  exact hb f

/-- Both inequalities continue to hold on every completed section. -/
theorem exists_complexFibreFormL2FiniteCoordinates_two_sided_bounds :
    ∃ a > 0, ∃ b > 0, ∀ f : ComplexFibreFormL2 C σ hSmooth L P H,
      a * ‖f‖ ≤ ‖complexFibreFormL2FiniteCoordinates C σ hSmooth L P H f‖ ∧
      ‖complexFibreFormL2FiniteCoordinates C σ hSmooth L P H f‖ ≤ b * ‖f‖ := by
  obtain ⟨a, ha, b, hb, hbound⟩ :=
    exists_complexFibreIntegratedFiniteForm_two_sided_bounds C σ hSmooth L P H
  refine ⟨a, ha, b, hb, ?_⟩
  intro f
  apply (complexFibreFormL2Embedding_denseRange C σ hSmooth L P H).induction_on
    (p := fun f => a * ‖f‖ ≤ ‖complexFibreFormL2FiniteCoordinates C σ hSmooth L P H f‖ ∧
      ‖complexFibreFormL2FiniteCoordinates C σ hSmooth L P H f‖ ≤ b * ‖f‖) f
  · have hleft : IsClosed {f : ComplexFibreFormL2 C σ hSmooth L P H |
        a * ‖f‖ ≤ ‖complexFibreFormL2FiniteCoordinates C σ hSmooth L P H f‖} :=
      isClosed_le (continuous_const.mul continuous_norm)
        (complexFibreFormL2FiniteCoordinates C σ hSmooth L P H).continuous.norm
    have hright : IsClosed {f : ComplexFibreFormL2 C σ hSmooth L P H |
        ‖complexFibreFormL2FiniteCoordinates C σ hSmooth L P H f‖ ≤ b * ‖f‖} :=
      isClosed_le (complexFibreFormL2FiniteCoordinates C σ hSmooth L P H).continuous.norm
        (continuous_const.mul continuous_norm)
    exact hleft.inter hright
  · intro s
    simpa only [complexFibreFormL2FiniteCoordinates_coe, LinearIsometry.norm_map] using hbound s

theorem complexFibreFormL2FiniteCoordinates_injective :
    Function.Injective (complexFibreFormL2FiniteCoordinates C σ hSmooth L P H) := by
  obtain ⟨a, ha, _, _, hb⟩ :=
    exists_complexFibreFormL2FiniteCoordinates_two_sided_bounds C σ hSmooth L P H
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have h := (hb f).1
  rw [hf, norm_zero] at h
  have hnorm : ‖f‖ = 0 := by nlinarith [norm_nonneg f]
  exact norm_eq_zero.mp hnorm

end ArithCoh.Archimedean
