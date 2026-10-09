module

public import RequestProject.Archimedean.ComplexFibreGlobalChartTestPairing
public import RequestProject.Archimedean.ComplexFibreIntegratedFormCompletion

/-!
# Exact degree-one mixed pairing for actual global chart tests

The actual derivative vanishes off the same compact physical support. The
actual form descent law supplies its Jacobian density covariance, so the
proved complex partition localization applies directly to the genuine dbar.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance globalChartTestFormPairingPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Every actual form's zero-extended coefficient has the genuine anti-complex
coordinate law on the entire overlap. -/
theorem complexFibreOriginalFormCoefficient_transition
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i j : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreOriginalFormCoefficient C σ hSmooth L α i z =
      complexFibreLineFrameCoefficient C σ hSmooth L i j z *
        (complexFibreOriginalFormCoefficient C σ hSmooth L α j
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z) *
          star (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z)) := by
  classical
  have hi : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target := hz.1
  have ht : ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) z ∈
        (complexFibreLineFrameChart C σ hSmooth L j).target :=
    (complexFibreLineFrameChart C σ hSmooth L j).map_source hz.2
  rw [complexFibreOriginalFormCoefficient, dif_pos hi,
    complexFibreOriginalFormCoefficient, dif_pos ht]
  exact complexFibreLine01Coefficient_overlap C σ hSmooth L
    (complexFibreOpenLineOneTopEquiv C σ hSmooth L α) i j z hz

theorem complexFibreOriginalFormCoefficient_continuousOn
    (α : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    ContinuousOn (complexFibreOriginalFormCoefficient C σ hSmooth L α i)
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  classical
  obtain ⟨F, hF, heq⟩ := complexFibreOpenLine01_exists_smoothCoefficient C σ hSmooth L ⊤ α i
  apply (hF.continuousOn.mono (fun _ hz => ⟨hz, mem_univ _⟩)).congr
  intro z hz
  rw [complexFibreOriginalFormCoefficient, dif_pos hz]
  exact (heq ⟨z, hz, mem_univ _⟩).symm

/-- The actual dbar has no support outside the original physical compact set. -/
theorem complexFibreGlobalChartTest_dbar_zero_off_compact
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ))
    (j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L j).target)
    (hp : (complexFibreLineFrameChart C σ hSmooth L j).symm z ∉
      complexFibreGlobalChartTestCompact C σ hSmooth L i t) :
    (complexFibreOpenLineDbar C σ hSmooth L ⊤
      (complexFibreGlobalChartTest C σ hSmooth L i t)).val j ⟨z, hz, mem_univ _⟩ 1 = 0 := by
  letI := complexRationalPoint_t2Space C σ
  let φ := complexFibreLineFrameChart C σ hSmooth L
  have hclosed := (complexFibreGlobalChartTestCompact_isCompact C σ hSmooth L i t).isClosed
  have hn : ∀ᶠ p in 𝓝 ((φ j).symm z),
      p ∉ complexFibreGlobalChartTestCompact C σ hSmooth L i t :=
    hclosed.isOpen_compl.mem_nhds hp
  have heq : complexFibreGlobalChartTestCoefficient C σ hSmooth L i t j =ᶠ[𝓝 z] 0 :=
    (((φ j).continuousAt_symm hz).eventually hn).mono (fun w hw =>
      complexFibreGlobalChartTestCoefficient_zero_off_compact C σ hSmooth L i t j w hw)
  have hd := complexFibreOpenLineDbar_apply_of_representative C σ hSmooth L ⊤
    (complexFibreGlobalChartTest C σ hSmooth L i t) j
    (complexFibreGlobalChartTestCoefficient C σ hSmooth L i t j) z
    (fun w => (complexFibreGlobalChartTest_apply C σ hSmooth L i t j w).symm)
    ⟨hz, mem_univ _⟩
  rw [hd]
  change localDbar (complexFibreGlobalChartTestCoefficient C σ hSmooth L i t j) z * star (1 : ℂ) = 0
  rw [localDbar_eq_of_eventuallyEq heq]
  simp [localDbar]

/-- The selected scalar form coefficient is the actual chart dbar everywhere. -/
theorem complexFibreOriginalFormCoefficient_globalChartTest_dbar_self
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ)) (z : ℂ) :
    complexFibreOriginalFormCoefficient C σ hSmooth L
      (complexFibreOpenLineDbar C σ hSmooth L ⊤
        (complexFibreGlobalChartTest C σ hSmooth L i t)) i z = localDbar t z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target
  · rw [complexFibreOriginalFormCoefficient, dif_pos hz,
      complexFibreGlobalChartTest_dbar_coefficient_self C σ hSmooth L i t z hz]
  · rw [complexFibreOriginalFormCoefficient, dif_neg hz]
    exact (image_eq_zero_of_notMem_tsupport (fun hs => hz
      ((chartDbar _ t).tsupport_subset hs))).symm

/-- Exact integrated degree-one pairing against the actual derivative of the
constructed global chart test, with no area density in degree one. -/
theorem complexFibreIntegratedFormPairing_globalChartTest_dbar
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L)
    (t : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i, ℂ))
    (η : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedFormPairing C σ hSmooth L P H
      (complexFibreOpenLineDbar C σ hSmooth L ⊤
        (complexFibreGlobalChartTest C σ hSmooth L i t)) η =
      ∫ z, (H.weight i z : ℂ) * star (localDbar t z) *
        complexFibreOriginalFormCoefficient C σ hSmooth L η i z := by
  classical
  let δ := complexFibreOpenLineDbar C σ hSmooth L ⊤
    (complexFibreGlobalChartTest C σ hSmooth L i t)
  let D := complexFibreOriginalFormCoefficient C σ hSmooth L δ
  let V := complexFibreOriginalFormCoefficient C σ hSmooth L η
  let q := fun j z => complexFibreLineMetricPairing C σ hSmooth L H j z (D j z) (V j z)
  have hself : ∀ z, q i z = (H.weight i z : ℂ) * star (localDbar t z) * V i z := by
    intro z
    dsimp only [q, D, δ]
    rw [complexFibreOriginalFormCoefficient_globalChartTest_dbar_self]
    rfl
  have hcov : ∀ j k z, z ∈ ((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L k)).source →
      q j z = Complex.normSq (deriv
        ((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L k)) z) •
        q k (((complexFibreLineFrameChart C σ hSmooth L j).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L k)) z) := by
    intro j k z hz
    dsimp only [q, D, V]
    rw [complexFibreOriginalFormCoefficient_transition C σ hSmooth L δ j k hz,
      complexFibreOriginalFormCoefficient_transition C σ hSmooth L η j k hz,
      complexFibreLineMetricPairing_transition C σ hSmooth L H j k z hz]
    simp only [complexFibreLineMetricPairing, Complex.real_smul, Complex.star_def,
      map_mul, Complex.conj_conj, Complex.normSq_eq_conj_mul_self]
    ring
  have ht : ∀ j z, z ∉ (complexFibreLineFrameChart C σ hSmooth L j).target → q j z = 0 := by
    intro j z hz
    simp [q, D, complexFibreOriginalFormCoefficient, hz, complexFibreLineMetricPairing]
  have hs : ∀ j z, z ∈ (complexFibreLineFrameChart C σ hSmooth L j).target →
      (complexFibreLineFrameChart C σ hSmooth L j).symm z ∉
        (complexFibreLineFrameChart C σ hSmooth L i).source → q j z = 0 := by
    intro j z hz hp
    have hd : D j z = 0 := by
      change complexFibreOriginalFormCoefficient C σ hSmooth L δ j z = 0
      rw [complexFibreOriginalFormCoefficient, dif_pos hz]
      exact complexFibreGlobalChartTest_dbar_zero_off_compact C σ hSmooth L i t j z hz
        (fun hk => hp (complexFibreGlobalChartTestCompact_subset C σ hSmooth L i t hk))
    simp only [q, hd, complexFibreLineMetricPairing, map_zero, mul_zero, zero_mul]
  have hint : ∀ j : P.frames, Integrable (fun z =>
      P.weight j ((complexFibreLineFrameChart C σ hSmooth L i).symm z) • q i z) := by
    intro j
    have hc : ContinuousOn (fun z =>
        (P.weight j ((complexFibreLineFrameChart C σ hSmooth L i).symm z) : ℂ) *
          (H.weight i z : ℂ) * V i z)
        (complexFibreLineFrameTarget C σ hSmooth L i) :=
      ((Complex.continuous_ofReal.comp_continuousOn (P.smooth j i).continuousOn).mul
        (Complex.continuous_ofReal.comp_continuousOn (H.smooth i).continuousOn)).mul
          (complexFibreOriginalFormCoefficient_continuousOn C σ hSmooth L η i)
    have hi := chartTest_conj_mul_integrable (chartDbar _ t) hc
    convert hi using 1
    funext z
    rw [hself]
    simp only [Complex.real_smul, chartDbar_apply]
    ring
  have hloc := complexFibreFrameDensity_integral_localization C σ hSmooth L P i q hcov ht hs hint
  have hleft : complexFibreIntegratedFormPairing C σ hSmooth L P H δ η =
      ∑ j : P.frames, ∫ z, complexFibrePartitionChartWeight C σ hSmooth L P j z • q j.val z := by
    unfold complexFibreIntegratedFormPairing
    apply Finset.sum_congr rfl
    intro j _
    apply integral_congr_ae
    exact Eventually.of_forall (fun z => by
      simp only [complexFibreSupportedFormPairingDensity, q, D, V,
        complexFibreLineMetricPairing, Complex.real_smul])
  rw [hleft, hloc]
  apply integral_congr_ae
  exact Eventually.of_forall hself

end ArithCoh.Archimedean
