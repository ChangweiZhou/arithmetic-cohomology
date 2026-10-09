module

public import RequestProject.Archimedean.ComplexFibreGlobalChartTests
public import RequestProject.Archimedean.ComplexFibreIntegratedLinePairing
public import RequestProject.Archimedean.ComplexFibreLineMetricPairing

/-!
# Exact mixed-pairing localization of actual global chart tests

The complex change-of-variables statement uses the proved actual real
Jacobian. Transporting each finite partition summand into the selected chart
and applying its actual sum-one identity removes the partition entirely.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance globalChartTestPairingPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The genuine chart Jacobian also transports complex-valued integrands. -/
theorem complexFibreFrameTransition_integral_image_complex
    (i j : ComplexFibreLineFrameChartIndex C σ L) (s : Set ℂ)
    (hs : MeasurableSet s)
    (hsub : s ⊆ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) (g : ℂ → ℂ) :
    (∫ z in ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) '' s, g z) =
      ∫ z in s, Complex.normSq (deriv
        ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) •
        g (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) := by
  let T := (complexFibreLineFrameChart C σ hSmooth L i).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j)
  have hf : ∀ z ∈ s, HasFDerivWithinAt T (deriv T z • (1 : ℂ →L[ℝ] ℂ)) s z :=
    fun z hz => (complexFibreFrameTransition_hasDerivAt C σ hSmooth L i j
      (hsub hz)).complexToReal_fderiv.hasFDerivWithinAt
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume hs hf
    (T.injOn.mono hsub) g
  simpa only [complexScalar_real_det, abs_of_nonneg (Complex.normSq_nonneg _)] using h

/-- A proved density law, physical support, and the genuine partition sum
give exact localization; this lemma contains the change-of-variables proof. -/
theorem complexFibreFrameDensity_integral_localization
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (q : ComplexFibreLineFrameChartIndex C σ L → ℂ → ℂ)
    (hcov : ∀ j k z, z ∈ ((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L k)).source →
      q j z = Complex.normSq (deriv
        ((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L k)) z) •
        q k (((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L k)) z))
    (htarget : ∀ j z, z ∉ (complexFibreLineFrameChart C σ hSmooth L j).target → q j z = 0)
    (hsupport : ∀ j z, z ∈ (complexFibreLineFrameChart C σ hSmooth L j).target →
      (complexFibreLineFrameChart C σ hSmooth L j).symm z ∉
        (complexFibreLineFrameChart C σ hSmooth L i).source → q j z = 0)
    (hint : ∀ j : P.frames, Integrable (fun z =>
      P.weight j ((complexFibreLineFrameChart C σ hSmooth L i).symm z) • q i z)) :
    (∑ j : P.frames, ∫ z, complexFibrePartitionChartWeight C σ hSmooth L P j z • q j.val z) =
      ∫ z, q i z := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L
  have hterm : ∀ j : P.frames,
      (∫ z, complexFibrePartitionChartWeight C σ hSmooth L P j z • q j.val z) =
        ∫ z, P.weight j ((φ i).symm z) • q i z := by
    intro j
    let T := (φ j.val).symm.trans (φ i)
    let α := fun z => complexFibrePartitionChartWeight C σ hSmooth L P j z • q j.val z
    let β := fun z => P.weight j ((φ i).symm z) • q i z
    have hα : ∫ z in T.source, α z = ∫ z, α z := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      by_cases ht : z ∈ (φ j.val).target
      · have hp : (φ j.val).symm z ∉ (φ i).source := fun hp => hz ⟨ht, hp⟩
        dsimp only [α]
        rw [hsupport j.val z ht hp, smul_zero]
      · dsimp only [α]
        rw [htarget j.val z ht, smul_zero]
    have hβ : ∫ z in T '' T.source, β z = ∫ z, β z := by
      rw [T.image_source_eq_target]
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      by_cases ht : z ∈ (φ i).target
      · have hp : (φ i).symm z ∉ (φ j.val).source := fun hp => hz ⟨ht, hp⟩
        have hw : P.weight j ((φ i).symm z) = 0 :=
          image_eq_zero_of_notMem_tsupport (fun hs => hp (P.support j hs))
        exact (congrArg (fun a : ℝ => a • q i z) hw).trans (zero_smul _ _)
      · dsimp only [β]
        rw [htarget i z ht, smul_zero]
    rw [← hα, ← hβ,
      complexFibreFrameTransition_integral_image_complex C σ hSmooth L j.val i
        T.source T.open_source.measurableSet (fun _ hz => hz) β]
    apply setIntegral_congr_fun T.open_source.measurableSet
    intro z hz
    have hinv : (φ i).symm (T z) = (φ j.val).symm z := (φ i).left_inv hz.2
    dsimp only [α, β]
    rw [complexFibrePartitionChartWeight_apply C σ hSmooth L P j hz.1,
      hcov j.val i z hz, hinv]
    exact smul_comm _ _ _
  simp_rw [hterm]
  rw [← integral_finset_sum _ (fun j _ => hint j)]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => by
    change (∑ j : P.frames, P.weight j ((φ i).symm z) • q i z) = q i z
    rw [← Finset.sum_smul, P.sum_one, one_smul])

/-- The literal zero-extended selected coefficient is exactly the input test
on the entire plane, not only on the chart target. -/
theorem complexFibreOriginalLineCoefficient_globalChartTest_self
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ)) (z : ℂ) :
    complexFibreOriginalLineCoefficient C σ hSmooth L
      (complexFibreGlobalChartTest C σ hSmooth L i t) i z = t z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target
  · rw [complexFibreOriginalLineCoefficient, dif_pos hz,
      complexFibreGlobalChartTest_apply_self C σ hSmooth L i t z hz]
  · rw [complexFibreOriginalLineCoefficient, dif_neg hz]
    exact (image_eq_zero_of_notMem_tsupport (fun hs => hz (t.tsupport_subset hs))).symm

/-- A conjugated chart test times any continuous chart coefficient is an
integrable function on the plane, with support inside the test support. -/
theorem chartTest_conj_mul_integrable {Ω : Opens ℂ} (t : 𝓓(Ω, ℂ))
    {F : ℂ → ℂ} (hF : ContinuousOn F Ω) : Integrable (fun z => star (t z) * F z) := by
  have hc : Continuous (fun z => star (t z) * F z) := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z ∈ tsupport t
    · exact (continuous_star.comp t.contDiff.continuous).continuousAt.mul
        (hF.continuousAt (Ω.isOpen.mem_nhds (t.tsupport_subset hz)))
    · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
      exact (notMem_tsupport_iff_eventuallyEq.mp hz).mono (fun w hw => by
        change t w = 0 at hw
        simp only [hw, star_zero, zero_mul])
  exact hc.integrable_of_hasCompactSupport
    ((t.hasCompactSupport.comp_left (g := star) (star_zero ℂ)).mul_right)

/-- Exact integrated scalar pairing against an arbitrary actual global chart
lift. Every partition summand has been transported, then sum-one is used. -/
theorem complexFibreIntegratedLinePairing_globalChartTest
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ))
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedLinePairing C σ hSmooth L P A H
      (complexFibreGlobalChartTest C σ hSmooth L i t) f =
      ∫ z, ((A.weight i z * H.weight i z : ℝ) : ℂ) * star (t z) *
        complexFibreOriginalLineCoefficient C σ hSmooth L f i z := by
  classical
  let u := complexFibreGlobalChartTest C σ hSmooth L i t
  let F := complexFibreOriginalLineCoefficient C σ hSmooth L f
  let U := complexFibreOriginalLineCoefficient C σ hSmooth L u
  let q := fun j z => A.weight j z •
    complexFibreLineMetricPairing C σ hSmooth L H j z (U j z) (F j z)
  have hself : ∀ z, q i z =
      ((A.weight i z * H.weight i z : ℝ) : ℂ) * star (t z) * F i z := by
    intro z
    dsimp only [q, U, u]
    rw [complexFibreOriginalLineCoefficient_globalChartTest_self]
    simp only [complexFibreLineMetricPairing, Complex.real_smul, Complex.ofReal_mul,
      Complex.star_def]
    ring
  have hcov : ∀ j k z, z ∈ ((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L k)).source →
      q j z = Complex.normSq (deriv
        ((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L k)) z) •
        q k (((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L k)) z) := by
    intro j k z hz
    dsimp only [q, U, F]
    rw [complexFibreOriginalLineCoefficient_transition C σ hSmooth L u j k hz,
      complexFibreOriginalLineCoefficient_transition C σ hSmooth L f j k hz,
      complexFibreLineMetricPairing_transition C σ hSmooth L H j k z hz,
      A.transition j k z hz, mul_smul]
  have ht : ∀ j z, z ∉ (complexFibreLineFrameChart C σ hSmooth L j).target → q j z = 0 := by
    intro j z hz
    simp [q, U, complexFibreOriginalLineCoefficient, hz, complexFibreLineMetricPairing]
  have hs : ∀ j z, z ∈ (complexFibreLineFrameChart C σ hSmooth L j).target →
      (complexFibreLineFrameChart C σ hSmooth L j).symm z ∉
        (complexFibreLineFrameChart C σ hSmooth L i).source → q j z = 0 := by
    intro j z hz hp
    have hu : U j z = 0 := by
      change complexFibreOriginalLineCoefficient C σ hSmooth L u j z = 0
      rw [complexFibreOriginalLineCoefficient, dif_pos hz]
      exact complexFibreGlobalChartTest_zero_off_compact C σ hSmooth L i t j
        ⟨z, hz, mem_univ _⟩
        (fun hk => hp (complexFibreGlobalChartTestCompact_subset C σ hSmooth L i t hk))
    simp only [q, hu, complexFibreLineMetricPairing, map_zero, mul_zero, zero_mul, smul_zero]
  have hint : ∀ j : P.frames, Integrable (fun z =>
      P.weight j ((complexFibreLineFrameChart C σ hSmooth L i).symm z) • q i z) := by
    intro j
    have hc : ContinuousOn (fun z =>
        (P.weight j ((complexFibreLineFrameChart C σ hSmooth L i).symm z) : ℂ) *
          ((A.weight i z * H.weight i z : ℝ) : ℂ) * F i z)
        (complexFibreLineFrameTarget C σ hSmooth L i) :=
      ((Complex.continuous_ofReal.comp_continuousOn (P.smooth j i).continuousOn).mul
        (Complex.continuous_ofReal.comp_continuousOn
          ((A.smooth i).continuousOn.mul (H.smooth i).continuousOn))).mul
            (complexFibreOriginalLineCoefficient_continuousOn C σ hSmooth L f i)
    have hi := chartTest_conj_mul_integrable t hc
    convert hi using 1
    funext z
    rw [hself]
    simp only [Complex.real_smul]
    ring
  have hloc := complexFibreFrameDensity_integral_localization C σ hSmooth L P i q hcov ht hs hint
  have hleft : complexFibreIntegratedLinePairing C σ hSmooth L P A H u f =
      ∑ j : P.frames, ∫ z, complexFibrePartitionChartWeight C σ hSmooth L P j z • q j.val z := by
    unfold complexFibreIntegratedLinePairing
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by
      simp only [complexFibreSupportedLinePairingDensity, q, U, F,
        complexFibreLineMetricPairing, Complex.real_smul, Complex.ofReal_mul, Complex.star_def]
      ring)
  rw [hleft, hloc]
  apply integral_congr_ae
  exact Eventually.of_forall hself

/-- The diagonal specializes to the exact area-metric weighted chart norm. -/
theorem complexFibreIntegratedScalarEnergy_globalChartTest
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ)) :
    complexFibreIntegratedScalarEnergy C σ hSmooth L P A H
      (complexFibreGlobalChartTest C σ hSmooth L i t) =
      chartWeightedNormSq (fun z => A.weight i z * H.weight i z) t := by
  have h := complexFibreIntegratedLinePairing_globalChartTest C σ hSmooth L P A H i t
    (complexFibreGlobalChartTest C σ hSmooth L i t)
  rw [complexFibreIntegratedLinePairing_self] at h
  simp_rw [complexFibreOriginalLineCoefficient_globalChartTest_self] at h
  have heq : (fun z => ((A.weight i z * H.weight i z : ℝ) : ℂ) * star (t z) * t z) =
      fun z => ((A.weight i z * H.weight i z * ‖t z‖ ^ 2 : ℝ) : ℂ) := by
    funext z
    rw [← Complex.normSq_eq_norm_sq]
    simp only [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, Complex.star_def, mul_assoc]
  rw [heq, integral_complex_ofReal] at h
  exact Complex.ofReal_injective h

end ArithCoh.Archimedean
