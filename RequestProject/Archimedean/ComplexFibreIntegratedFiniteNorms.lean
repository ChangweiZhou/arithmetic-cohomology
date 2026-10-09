module

public import RequestProject.Archimedean.ComplexFibreLineL2Completion
public import RequestProject.Archimedean.ComplexFibreFiniteCoefficientReconstruction
public import RequestProject.Archimedean.ComplexFibreFiniteOverlapTransport
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# The integrated Hilbert norm and the actual finite coefficient norm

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

local instance integratedFiniteNormsPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

theorem complexFibrePartitionCoefficientTest_eq_weight_original
    (i : P.frames) (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (z : ℂ) :
    complexFibrePartitionCoefficientTest C σ hSmooth L P i f z =
      complexFibrePartitionChartWeight C σ hSmooth L P i z •
        complexFibreOriginalLineCoefficient C σ hSmooth L f i.val z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · rw [complexFibrePartitionCoefficientTest_apply C σ hSmooth L P i f hz,
      complexFibrePartitionChartWeight_apply C σ hSmooth L P i hz,
      complexFibreOriginalLineCoefficient, dif_pos hz]
  · rw [complexFibrePartitionCoefficientTest_apply_of_notMem C σ hSmooth L P i f hz]
    simp only [complexFibrePartitionChartWeight, if_neg hz, zero_smul]

/-- The positive density lower bound is proved on the actual compact carrier;
no lower bound for the vanishing partition weight is required. -/
theorem exists_complexFibreAreaMetric_patch_lower (i : P.frames) :
    ∃ δ > 0, ∀ z ∈ complexFibrePartitionChartCompact C σ hSmooth L P i,
      δ ≤ A.weight i.val z * H.weight i.val z := by
  have hsub := complexFibrePartitionChartCompact_subset C σ hSmooth L P i
  exact (complexFibrePartitionChartCompact_isCompact C σ hSmooth L P i).exists_forall_le'
    (((A.smooth i.val).continuousOn.mul (H.smooth i.val).continuousOn).mono hsub)
    (fun z hz => mul_pos (A.positive i.val z (hsub hz)) (H.positive i.val z (hsub hz)))

theorem exists_complexFibreFiniteL2_component_integrated_bound (i : P.frames) :
    ∃ B ≥ 0, ∀ f : ComplexFibreLineEnergySection C σ hSmooth L P A H,
      ‖complexFibreFiniteL2Coordinates C σ hSmooth L P
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f) i‖ ≤ B * ‖f‖ := by
  classical
  obtain ⟨δ, hδ, hlower⟩ := exists_complexFibreAreaMetric_patch_lower C σ hSmooth L P A H i
  refine ⟨Real.sqrt (1 / δ), Real.sqrt_nonneg _, ?_⟩
  intro f
  let s := complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f
  let u := complexFibrePartitionCoefficientTest C σ hSmooth L P i s
  have hratio : 0 ≤ 1 / δ := le_of_lt (one_div_pos.mpr hδ)
  have hu : Integrable (fun z : ℂ => ‖u z‖ ^ 2) :=
    (u.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (u.hasCompactSupport.comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp))
  have hd := complexFibreSupportedScalarEnergyDensity_integrable C σ hSmooth L P A H s i
  have hpoint : ∀ z : ℂ, ‖u z‖ ^ 2 ≤ (1 / δ) *
      complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H s i z := by
    intro z
    by_cases hz : z ∈ complexFibrePartitionChartCompact C σ hSmooth L P i
    · let χ := complexFibrePartitionChartWeight C σ hSmooth L P i z
      have hχ : 0 ≤ χ := complexFibrePartitionChartWeight_nonneg C σ hSmooth L P i z
      have hχone : χ ≤ 1 := complexFibrePartitionChartWeight_le_one C σ hSmooth L P i z
      have hweight : χ ^ 2 ≤ (1 / δ) * (χ * (A.weight i.val z * H.weight i.val z)) := by
        calc
          χ ^ 2 ≤ χ := by nlinarith
          _ = (1 / δ) * (χ * δ) := by field_simp [hδ.ne']
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hlower z hz) hχ) hratio
      change ‖complexFibrePartitionCoefficientTest C σ hSmooth L P i s z‖ ^ 2 ≤ _
      rw [complexFibrePartitionCoefficientTest_eq_weight_original C σ hSmooth L P i s z,
        norm_smul, Real.norm_of_nonneg hχ, mul_pow]
      calc
        _ ≤ ((1 / δ) * (χ * (A.weight i.val z * H.weight i.val z))) *
            ‖complexFibreOriginalLineCoefficient C σ hSmooth L s i.val z‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hweight (sq_nonneg _)
        _ = _ := by
          simp only [complexFibreSupportedScalarEnergyDensity, complexFibreLineScalarEnergyDensity,
            Complex.normSq_eq_norm_sq]
          dsimp only [χ]
          ring
    · have hztest : u z = 0 := image_eq_zero_of_notMem_tsupport
        (fun ht => hz (complexFibrePartitionCoefficientTest_tsupport C σ hSmooth L P i s ht))
      rw [hztest, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg hratio
        (complexFibreSupportedScalarEnergyDensity_nonneg C σ hSmooth L P A H s i z)
  have hselected : (∫ z, complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H s i z) ≤
      complexFibreIntegratedScalarEnergy C σ hSmooth L P A H s := by
    unfold complexFibreIntegratedScalarEnergy
    exact Finset.single_le_sum
      (f := fun j : P.frames => ∫ z : ℂ,
        complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H s j z)
      (fun j _ => integral_nonneg
        (complexFibreSupportedScalarEnergyDensity_nonneg C σ hSmooth L P A H s j))
      (Finset.mem_univ i)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hratio, complexFibreLineEnergySection_norm_sq]
  change ‖chartTestL2 u‖ ^ 2 ≤ (1 / δ) * complexFibreIntegratedScalarEnergy C σ hSmooth L P A H s
  rw [chartTestL2_norm_sq]
  calc
    _ ≤ ∫ z, (1 / δ) * complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H s i z :=
      integral_mono hu (hd.const_mul _) hpoint
    _ = (1 / δ) * ∫ z, complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H s i z :=
      integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left hselected hratio

/-- The exact finite coordinate map is bounded for the actual integrated norm. -/
theorem exists_complexFibreFiniteL2_integrated_upper_bound :
    ∃ B ≥ 0, ∀ f : ComplexFibreLineEnergySection C σ hSmooth L P A H,
      ‖complexFibreFiniteL2Coordinates C σ hSmooth L P
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)‖ ≤ B * ‖f‖ := by
  classical
  choose b hb hbound using (fun i : P.frames =>
    exists_complexFibreFiniteL2_component_integrated_bound C σ hSmooth L P A H i)
  have hsum : 0 ≤ ∑ i, b i := Finset.sum_nonneg (fun i _ => hb i)
  refine ⟨∑ i, b i, hsum, ?_⟩
  intro f
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hsum (norm_nonneg _))).mpr
  intro i
  exact (hbound i f).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)) (norm_nonneg _))

theorem exists_complexFibrePartitionOverlap_multiplier_constants
    (i j : P.frames) (m : ℂ → ℂ)
    (hm : ContinuousOn m (complexFibrePartitionOverlapCompact C σ hSmooth L P i j)) :
    ∃ A ≥ 0, ∃ δ > 0,
      (∀ z ∈ complexFibrePartitionOverlapCompact C σ hSmooth L P i j,
        ‖m z‖ ^ 2 ≤ A) ∧
      (∀ z ∈ complexFibrePartitionOverlapCompact C σ hSmooth L P i j,
        δ ≤ Complex.normSq (deriv
          ((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j.val)) z)) := by
  let S := complexFibrePartitionOverlapCompact C σ hSmooth L P i j
  let T := (complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j.val)
  have hS := complexFibrePartitionOverlapCompact_isCompact C σ hSmooth L P i j
  have hsub := complexFibrePartitionOverlapCompact_subset_overlap C σ hSmooth L P i j
  obtain ⟨A, hA⟩ := hS.bddAbove_image
    (hm.norm.pow 2)
  have hJ : ContinuousOn (fun z => Complex.normSq (deriv T z)) S :=
    Complex.continuous_normSq.comp_continuousOn
      (((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i.val j.val).deriv).continuousOn.mono hsub)
  obtain ⟨δ, hδ, hlower⟩ := hS.exists_forall_le' hJ (fun z hz =>
    Complex.normSq_pos.mpr (complexFibreFrameTransition_deriv_ne_zero C σ hSmooth L
      i.val j.val (hsub hz)))
  refine ⟨max A 0, le_max_right _ _, δ, hδ, ?_, hlower⟩
  intro z hz
  exact (hA (mem_image_of_mem _ hz)).trans (le_max_left _ _)

set_option maxHeartbeats 800000 in
/-- Compact multiplier control and the actual overlap Jacobian give a uniform
bound for every original chart test coefficient. -/
theorem exists_complexFibrePartitionOverlap_multiplier_integral_bound
    (i j : P.frames) (m : ℂ → ℂ)
    (hm : ContinuousOn m (complexFibrePartitionOverlapCompact C σ hSmooth L P i j)) :
    ∃ B ≥ 0, ∀ u : 𝓓(complexFibreLineFrameTarget C σ hSmooth L j.val, ℂ),
      (∫ z in complexFibrePartitionOverlapCompact C σ hSmooth L P i j,
        ‖m z *
          u (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j.val)) z)‖ ^ 2) ≤
        B * ‖chartTestL2 u‖ ^ 2 := by
  obtain ⟨A, hA, δ, hδ, hupper, hlower⟩ :=
    exists_complexFibrePartitionOverlap_multiplier_constants C σ hSmooth L P i j m hm
  refine ⟨A / δ, div_nonneg hA hδ.le, ?_⟩
  intro u
  let S := complexFibrePartitionOverlapCompact C σ hSmooth L P i j
  let T := (complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j.val)
  have hS := complexFibrePartitionOverlapCompact_isCompact C σ hSmooth L P i j
  have hsub := complexFibrePartitionOverlapCompact_subset_overlap C σ hSmooth L P i j
  have hT : ContinuousOn T S := T.continuousOn.mono hsub
  have hu : ContinuousOn (fun z => u (T z)) S := u.contDiff.continuous.comp_continuousOn hT
  have hJ : ContinuousOn (fun z => Complex.normSq (deriv T z)) S :=
    Complex.continuous_normSq.comp_continuousOn
      (((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i.val j.val).deriv).continuousOn.mono hsub)
  have hleft : IntegrableOn (fun z => ‖m z * u (T z)‖ ^ 2) S :=
    ContinuousOn.integrableOn_compact hS ((hm.mul hu).norm.pow 2)
  have hright : IntegrableOn
      (fun z => (A / δ) * (Complex.normSq (deriv T z) * ‖u (T z)‖ ^ 2)) S :=
    ContinuousOn.integrableOn_compact hS (continuousOn_const.mul (hJ.mul (hu.norm.pow 2)))
  have hfull : Integrable (fun z : ℂ => ‖u z‖ ^ 2) :=
    (u.contDiff.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (u.hasCompactSupport.comp_left (g := fun a : ℂ => ‖a‖ ^ 2) (by simp))
  have hpoint : ∀ z ∈ S, ‖m z * u (T z)‖ ^ 2 ≤
      (A / δ) * (Complex.normSq (deriv T z) * ‖u (T z)‖ ^ 2) := by
    intro z hz
    have hratio : A ≤ (A / δ) * Complex.normSq (deriv T z) := by
      calc
        A = (A / δ) * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (hlower z hz) (div_nonneg hA hδ.le)
    rw [norm_mul, mul_pow]
    calc
      _ ≤ A * ‖u (T z)‖ ^ 2 := mul_le_mul_of_nonneg_right (hupper z hz) (sq_nonneg _)
      _ ≤ ((A / δ) * Complex.normSq (deriv T z)) * ‖u (T z)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
      _ = _ := by ring
  calc
    _ ≤ ∫ z in S, (A / δ) * (Complex.normSq (deriv T z) * ‖u (T z)‖ ^ 2) :=
      integral_mono_ae hleft hright ((ae_restrict_mem hS.isClosed.measurableSet).mono
        (fun z hz => hpoint z hz))
    _ = (A / δ) * ∫ z in T '' S, ‖u z‖ ^ 2 := by
      rw [integral_const_mul,
        ← complexFibreFrameTransition_integral_image C σ hSmooth L i.val j.val S
          hS.isClosed.measurableSet hsub (fun z => ‖u z‖ ^ 2)]
    _ ≤ (A / δ) * ∫ z : ℂ, ‖u z‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hfull (Filter.Eventually.of_forall (fun z => sq_nonneg ‖u z‖)))
        (div_nonneg hA hδ.le)
    _ = _ := by rw [chartTestL2_norm_sq]

/-- A literal square root of the actual supported area-metric weight. -/
def complexFibreIntegratedWeightRoot (i : P.frames) (z : ℂ) : ℂ :=
  (Real.sqrt (complexFibrePartitionChartWeight C σ hSmooth L P i z *
    (A.weight i.val z * H.weight i.val z)) : ℂ)

theorem complexFibreIntegratedWeightRoot_continuous (i : P.frames) :
    Continuous (complexFibreIntegratedWeightRoot C σ hSmooth L P A H i) :=
  Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
    (chartSupportedRealProduct_continuous
      (Ω := complexFibreLineFrameTarget C σ hSmooth L i.val)
      (complexFibrePartitionChartWeight_contDiff C σ hSmooth L P i).continuous
      ((complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i).trans
        (complexFibrePartitionChartCompact_subset C σ hSmooth L P i))
      ((A.smooth i.val).continuousOn.mul (H.smooth i.val).continuousOn)))

theorem complexFibreIntegratedWeightRoot_eq_zero_off
    (i : P.frames) {z : ℂ}
    (hz : z ∉ complexFibrePartitionChartCompact C σ hSmooth L P i) :
    complexFibreIntegratedWeightRoot C σ hSmooth L P A H i z = 0 := by
  have hw : complexFibrePartitionChartWeight C σ hSmooth L P i z = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun ht => hz (complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i ht))
  simp only [complexFibreIntegratedWeightRoot, hw, zero_mul, Real.sqrt_zero, Complex.ofReal_zero]

theorem complexFibreIntegratedWeightRoot_energy
    (i : P.frames) (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (z : ℂ) :
    ‖complexFibreIntegratedWeightRoot C σ hSmooth L P A H i z *
      complexFibreOriginalLineCoefficient C σ hSmooth L f i.val z‖ ^ 2 =
      complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i z := by
  classical
  have hq : 0 ≤ complexFibrePartitionChartWeight C σ hSmooth L P i z *
      (A.weight i.val z * H.weight i.val z) := by
    by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
    · exact mul_nonneg (complexFibrePartitionChartWeight_nonneg C σ hSmooth L P i z)
        (mul_nonneg (A.positive i.val z hz).le (H.positive i.val z hz).le)
    · simp only [complexFibrePartitionChartWeight, if_neg hz, zero_mul, le_refl]
  rw [norm_mul, mul_pow, complexFibreIntegratedWeightRoot, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hq]
  simp only [complexFibreSupportedScalarEnergyDensity, complexFibreLineScalarEnergyDensity,
    Complex.normSq_eq_norm_sq]
  ring

def complexFibreIntegratedCoefficientMultiplier (i j : P.frames) (z : ℂ) : ℂ :=
  complexFibreIntegratedWeightRoot C σ hSmooth L P A H i z *
    complexFibreLineFrameCoefficient C σ hSmooth L i.val j.val z

theorem complexFibreIntegratedCoefficientMultiplier_continuousOn (i j : P.frames) :
    ContinuousOn (complexFibreIntegratedCoefficientMultiplier C σ hSmooth L P A H i j)
      (complexFibrePartitionOverlapCompact C σ hSmooth L P i j) :=
  (complexFibreIntegratedWeightRoot_continuous C σ hSmooth L P A H i).continuousOn.mul
    ((complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L i.val j.val).continuousOn.mono
      (complexFibrePartitionOverlapCompact_subset_overlap C σ hSmooth L P i j))

def complexFibreIntegratedCoefficientTransport
    (i j : P.frames) (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (z : ℂ) : ℂ :=
  complexFibreIntegratedCoefficientMultiplier C σ hSmooth L P A H i j z *
    complexFibrePartitionCoefficientTest C σ hSmooth L P j f
      (((complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j.val)) z)

theorem complexFibreIntegratedCoefficientTransport_eq_zero_off
    (i j : P.frames) (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    {z : ℂ} (hz : z ∉ complexFibrePartitionOverlapCompact C σ hSmooth L P i j) :
    complexFibreIntegratedCoefficientTransport C σ hSmooth L P A H i j f z = 0 := by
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
    by_contra h
    exact hmult.1 (complexFibreIntegratedWeightRoot_eq_zero_off C σ hSmooth L P A H i h)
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

theorem complexFibreIntegratedCoefficientTransport_norm_sq_integrable
    (i j : P.frames) (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    Integrable (fun z => ‖complexFibreIntegratedCoefficientTransport C σ hSmooth L P A H i j f z‖ ^ 2) := by
  let S := complexFibrePartitionOverlapCompact C σ hSmooth L P i j
  let T := (complexFibreLineFrameChart C σ hSmooth L i.val).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j.val)
  let u := complexFibrePartitionCoefficientTest C σ hSmooth L P j f
  let q := fun z => ‖complexFibreIntegratedCoefficientTransport C σ hSmooth L P A H i j f z‖ ^ 2
  have hS := complexFibrePartitionOverlapCompact_isCompact C σ hSmooth L P i j
  have hsub := complexFibrePartitionOverlapCompact_subset_overlap C σ hSmooth L P i j
  have hcont : ContinuousOn q S :=
    ((complexFibreIntegratedCoefficientMultiplier_continuousOn C σ hSmooth L P A H i j).mul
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
      rw [complexFibreIntegratedCoefficientTransport_eq_zero_off C σ hSmooth L P A H i j f hz,
        norm_zero, zero_pow (by decide : 2 ≠ 0)]
  rwa [heq] at hi

theorem exists_complexFibreIntegratedCoefficientTransport_integral_bound (i j : P.frames) :
    ∃ B ≥ 0, ∀ f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤,
      (∫ z : ℂ, ‖complexFibreIntegratedCoefficientTransport C σ hSmooth L P A H i j f z‖ ^ 2) ≤
        B * ‖complexFibreFiniteL2Coordinates C σ hSmooth L P f j‖ ^ 2 := by
  obtain ⟨B, hB, hb⟩ := exists_complexFibrePartitionOverlap_multiplier_integral_bound
    C σ hSmooth L P i j (complexFibreIntegratedCoefficientMultiplier C σ hSmooth L P A H i j)
    (complexFibreIntegratedCoefficientMultiplier_continuousOn C σ hSmooth L P A H i j)
  refine ⟨B, hB, ?_⟩
  intro f
  calc
    _ = ∫ z in complexFibrePartitionOverlapCompact C σ hSmooth L P i j,
        ‖complexFibreIntegratedCoefficientTransport C σ hSmooth L P A H i j f z‖ ^ 2 := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [complexFibreIntegratedCoefficientTransport_eq_zero_off C σ hSmooth L P A H i j f hz,
        norm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ ≤ _ := hb (complexFibrePartitionCoefficientTest C σ hSmooth L P j f)

theorem complexFibreIntegratedCoefficient_reconstruct
    (i : P.frames) (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (z : ℂ) :
    complexFibreIntegratedWeightRoot C σ hSmooth L P A H i z *
        complexFibreOriginalLineCoefficient C σ hSmooth L f i.val z =
      ∑ j : P.frames, complexFibreIntegratedCoefficientTransport C σ hSmooth L P A H i j f z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · rw [complexFibreOriginalLineCoefficient, dif_pos hz,
      complexFibreFiniteCoefficient_reconstruct C σ hSmooth L P f i.val hz, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    exact (mul_assoc _ _ _).symm
  · have hroot : complexFibreIntegratedWeightRoot C σ hSmooth L P A H i z = 0 :=
      complexFibreIntegratedWeightRoot_eq_zero_off C σ hSmooth L P A H i
        (fun ht => hz (complexFibrePartitionChartCompact_subset C σ hSmooth L P i ht))
    simp only [complexFibreIntegratedCoefficientTransport,
      complexFibreIntegratedCoefficientMultiplier, hroot, zero_mul, Finset.sum_const_zero]

theorem complexFibreSupportedScalarEnergyDensity_le_sum_transport
    (i : P.frames) (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (z : ℂ) :
    complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i z ≤
      (Fintype.card P.frames : ℝ) *
        ∑ j : P.frames, ‖complexFibreIntegratedCoefficientTransport C σ hSmooth L P A H i j f z‖ ^ 2 := by
  classical
  rw [← complexFibreIntegratedWeightRoot_energy C σ hSmooth L P A H i f z,
    complexFibreIntegratedCoefficient_reconstruct C σ hSmooth L P A H i f z]
  calc
    _ ≤ (∑ j : P.frames, ‖complexFibreIntegratedCoefficientTransport C σ hSmooth L P A H i j f z‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset P.frames)
        (fun j => ‖complexFibreIntegratedCoefficientTransport C σ hSmooth L P A H i j f z‖)
        (fun _ => (1 : ℝ))

theorem exists_complexFibreIntegratedEnergy_component_finite_bound (i : P.frames) :
    ∃ B ≥ 0, ∀ f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤,
      (∫ z, complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i z) ≤
        B * ‖complexFibreFiniteL2Coordinates C σ hSmooth L P f‖ ^ 2 := by
  classical
  choose b hb hbound using (fun j : P.frames =>
    exists_complexFibreIntegratedCoefficientTransport_integral_bound C σ hSmooth L P A H i j)
  let N : ℝ := Fintype.card P.frames
  let M : ℝ := ∑ j, b j
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg (fun j _ => hb j)
  refine ⟨N * M, mul_nonneg hN hM, ?_⟩
  intro f
  let U := complexFibreFiniteL2Coordinates C σ hSmooth L P f
  have ht := fun j : P.frames =>
    complexFibreIntegratedCoefficientTransport_norm_sq_integrable C σ hSmooth L P A H i j f
  have hsum : Integrable (fun z : ℂ => N *
      ∑ j : P.frames, ‖complexFibreIntegratedCoefficientTransport C σ hSmooth L P A H i j f z‖ ^ 2) :=
    (integrable_finset_sum _ (fun j _ => ht j)).const_mul N
  calc
    _ ≤ ∫ z : ℂ, N * ∑ j : P.frames,
        ‖complexFibreIntegratedCoefficientTransport C σ hSmooth L P A H i j f z‖ ^ 2 :=
      integral_mono (complexFibreSupportedScalarEnergyDensity_integrable C σ hSmooth L P A H f i)
        hsum (complexFibreSupportedScalarEnergyDensity_le_sum_transport C σ hSmooth L P A H i f)
    _ = N * ∑ j : P.frames,
        ∫ z : ℂ, ‖complexFibreIntegratedCoefficientTransport C σ hSmooth L P A H i j f z‖ ^ 2 := by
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
theorem exists_complexFibreFiniteL2_integrated_lower_bound :
    ∃ B ≥ 0, ∀ f : ComplexFibreLineEnergySection C σ hSmooth L P A H,
      ‖f‖ ≤ B * ‖complexFibreFiniteL2Coordinates C σ hSmooth L P
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)‖ := by
  classical
  choose b hb hbound using (fun i : P.frames =>
    exists_complexFibreIntegratedEnergy_component_finite_bound C σ hSmooth L P A H i)
  have hsum : 0 ≤ ∑ i, b i := Finset.sum_nonneg (fun i _ => hb i)
  refine ⟨Real.sqrt (∑ i, b i), Real.sqrt_nonneg _, ?_⟩
  intro f
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hsum, complexFibreLineEnergySection_norm_sq]
  change (∑ i, ∫ z, complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H
    (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f) i z) ≤ _
  calc
    _ ≤ ∑ i, b i * ‖complexFibreFiniteL2Coordinates C σ hSmooth L P
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)‖ ^ 2 :=
      Finset.sum_le_sum (fun i _ => hbound i _)
    _ = _ := (Finset.sum_mul _ _ _).symm

/-- Two positive constants compare exactly the genuine integrated smooth
carrier with its accepted finite sup-norm coefficient map. -/
theorem exists_complexFibreIntegratedFinite_two_sided_bounds :
    ∃ a > 0, ∃ b > 0, ∀ f : ComplexFibreLineEnergySection C σ hSmooth L P A H,
      a * ‖f‖ ≤ ‖complexFibreFiniteL2Coordinates C σ hSmooth L P
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)‖ ∧
      ‖complexFibreFiniteL2Coordinates C σ hSmooth L P
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)‖ ≤ b * ‖f‖ := by
  obtain ⟨u, hu, hupper⟩ := exists_complexFibreFiniteL2_integrated_upper_bound C σ hSmooth L P A H
  obtain ⟨l, hl, hlower⟩ := exists_complexFibreFiniteL2_integrated_lower_bound C σ hSmooth L P A H
  have hlp : 0 < l + 1 := by linarith
  refine ⟨1 / (l + 1), one_div_pos.mpr hlp, u + 1, by linarith, ?_⟩
  intro f
  constructor
  · have hb := (hlower f).trans (mul_le_mul_of_nonneg_right
      (show l ≤ l + 1 by linarith) (norm_nonneg _))
    calc
      _ ≤ (1 / (l + 1)) * ((l + 1) * ‖complexFibreFiniteL2Coordinates C σ hSmooth L P
          (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)‖) :=
        mul_le_mul_of_nonneg_left hb (le_of_lt (one_div_pos.mpr hlp))
      _ = _ := by field_simp [hlp.ne']
  · exact (hupper f).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- The specific map whose norm comparison was proved above. -/
def complexFibreIntegratedFiniteCoordinates :
    ComplexFibreLineEnergySection C σ hSmooth L P A H →ₗ[ℂ] (P.frames → ChartL2) :=
  (complexFibreFiniteL2Coordinates C σ hSmooth L P).comp
    (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H).toLinearMap

/-- Continuous extension of that exact coordinate map to the actual Hilbert
completion. The finite target retains its usual sup norm. -/
def complexFibreLineL2FiniteCoordinates :
    ComplexFibreLineL2 C σ hSmooth L P A H →L[ℂ] (P.frames → ChartL2) :=
  (complexFibreIntegratedFiniteCoordinates C σ hSmooth L P A H).extendOfNorm
    (complexFibreLineL2Embedding C σ hSmooth L P A H).toLinearMap

theorem complexFibreLineL2FiniteCoordinates_coe
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
      (complexFibreLineL2Embedding C σ hSmooth L P A H f) =
      complexFibreFiniteL2Coordinates C σ hSmooth L P
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f) := by
  obtain ⟨B, _, hb⟩ := exists_complexFibreFiniteL2_integrated_upper_bound C σ hSmooth L P A H
  apply LinearMap.extendOfNorm_eq (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H)
  refine ⟨B, fun f => ?_⟩
  change ‖complexFibreFiniteL2Coordinates C σ hSmooth L P
      (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)‖ ≤
    B * ‖complexFibreLineL2Embedding C σ hSmooth L P A H f‖
  rw [LinearIsometry.norm_map]
  exact hb f

/-- Both inequalities continue to hold on every completed section. -/
theorem exists_complexFibreLineL2FiniteCoordinates_two_sided_bounds :
    ∃ a > 0, ∃ b > 0, ∀ f : ComplexFibreLineL2 C σ hSmooth L P A H,
      a * ‖f‖ ≤ ‖complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f‖ ∧
      ‖complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f‖ ≤ b * ‖f‖ := by
  obtain ⟨a, ha, b, hb, hbound⟩ :=
    exists_complexFibreIntegratedFinite_two_sided_bounds C σ hSmooth L P A H
  refine ⟨a, ha, b, hb, ?_⟩
  intro f
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H).induction_on
    (p := fun f => a * ‖f‖ ≤ ‖complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f‖ ∧
      ‖complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f‖ ≤ b * ‖f‖) f
  · have hleft : IsClosed {f : ComplexFibreLineL2 C σ hSmooth L P A H |
        a * ‖f‖ ≤ ‖complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f‖} :=
      isClosed_le (continuous_const.mul continuous_norm)
        (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H).continuous.norm
    have hright : IsClosed {f : ComplexFibreLineL2 C σ hSmooth L P A H |
        ‖complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H f‖ ≤ b * ‖f‖} :=
      isClosed_le (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H).continuous.norm
        (continuous_const.mul continuous_norm)
    exact hleft.inter hright
  · intro s
    simpa only [complexFibreLineL2FiniteCoordinates_coe, LinearIsometry.norm_map] using hbound s

theorem complexFibreLineL2FiniteCoordinates_injective :
    Function.Injective (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H) := by
  obtain ⟨a, ha, _, _, hb⟩ :=
    exists_complexFibreLineL2FiniteCoordinates_two_sided_bounds C σ hSmooth L P A H
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  have h := (hb f).1
  rw [hf, norm_zero] at h
  have hnorm : ‖f‖ = 0 := by nlinarith [norm_nonneg f]
  exact norm_eq_zero.mp hnorm

end ArithCoh.Archimedean
