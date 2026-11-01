module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedLineEnergy

/-! # Definiteness and complex homogeneity of actual integrated scalar energy -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory


namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


@[simp] theorem complexFibreOriginalLineCoefficient_zero
    (i : 𝔛.ι) (z : ℂ) :
    complexFibreOriginalLineCoefficient 𝔛 0 i z = 0 := by
  classical
  simp [complexFibreOriginalLineCoefficient]

theorem complexFibreOriginalLineCoefficient_smul
    (a : ℂ) (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) (z : ℂ) :
    complexFibreOriginalLineCoefficient 𝔛 (a • f) i z =
      a * complexFibreOriginalLineCoefficient 𝔛 f i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · simp only [complexFibreOriginalLineCoefficient, dif_pos hz]
    rfl
  · simp only [complexFibreOriginalLineCoefficient, dif_neg hz, mul_zero]

@[simp] theorem complexFibreIntegratedScalarEnergy_zero
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) :
    complexFibreIntegratedScalarEnergy 𝔛 P A H 0 = 0 := by
  simp [complexFibreIntegratedScalarEnergy, complexFibreSupportedScalarEnergyDensity,
    complexFibreLineScalarEnergyDensity]

theorem complexFibreIntegratedScalarEnergy_eq_zero_iff
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreIntegratedScalarEnergy 𝔛 P A H f = 0 ↔ f = 0 := by
  classical
  constructor
  · intro hzero
    have hsum : (∑ i : P.frames, ∫ z,
        complexFibreSupportedScalarEnergyDensity 𝔛 P A H f i z) = 0 := hzero
    have hterm : ∀ i : P.frames, (∫ z,
        complexFibreSupportedScalarEnergyDensity 𝔛 P A H f i z) = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => integral_nonneg
        (complexFibreSupportedScalarEnergyDensity_nonneg 𝔛 P A H f i))).mp hsum
      exact fun i => h i (Finset.mem_univ i)
    have hpoint : ∀ (i : P.frames) z,
        complexFibreSupportedScalarEnergyDensity 𝔛 P A H f i z = 0 := by
      intro i z
      by_contra hne
      have hpos :=
        (complexFibreSupportedScalarEnergyDensity_continuous 𝔛 P A H f i).integral_pos_of_hasCompactSupport_nonneg_nonzero
            (μ := volume)
            (complexFibreSupportedScalarEnergyDensity_hasCompactSupport 𝔛 P A H f i)
            (complexFibreSupportedScalarEnergyDensity_nonneg 𝔛 P A H f i) hne
      rw [hterm i] at hpos
      exact lt_irrefl _ hpos
    apply Subtype.ext
    funext i z
    change f.val i z = 0
    let φ := complexFibreLineFrameChart 𝔛
    let p := (φ i).symm z.val
    have hi : z.val ∈ (φ i).target := z.property.1
    have hpos : ∃ k : P.frames, 0 < P.weight k p := by
      by_contra! h
      have hzero : ∀ k, P.weight k p = 0 := fun k => le_antisymm (h k) (P.nonneg k p)
      have hone := P.sum_one p
      simp only [hzero, Finset.sum_const_zero] at hone
      exact zero_ne_one hone
    obtain ⟨k, hk⟩ := hpos
    have hpk : p ∈ (φ k.val).source :=
      P.support k (subset_tsupport _ (Function.mem_support.mpr hk.ne'))
    let w := ((φ i).symm.trans (φ k.val)) z.val
    have hw : w ∈ (φ k.val).target := (φ k.val).map_source hpk
    have hψ : 0 < complexFibrePartitionChartWeight 𝔛 P k w := by
      rw [complexFibrePartitionChartWeight_apply 𝔛 P k hw]
      change 0 < P.weight k ((φ k.val).symm ((φ k.val) p))
      rw [(φ k.val).left_inv hpk]
      exact hk
    have hval := hpoint k w
    change complexFibrePartitionChartWeight 𝔛 P k w *
      (A.weight k.val w * (H.weight k.val w *
        Complex.normSq (complexFibreOriginalLineCoefficient 𝔛 f k.val w))) = 0 at hval
    have ha := (mul_eq_zero.mp hval).resolve_left hψ.ne'
    have hh := (mul_eq_zero.mp ha).resolve_left (A.positive k.val w hw).ne'
    have hn := (mul_eq_zero.mp hh).resolve_left (H.positive k.val w hw).ne'
    have hfkw : complexFibreOriginalLineCoefficient 𝔛 f k.val w = 0 :=
      Complex.normSq_eq_zero.mp hn
    have hfiz := complexFibreOriginalLineCoefficient_transition 𝔛 f i k.val
      (z := z.val) ⟨hi, hpk⟩
    rw [hfkw, mul_zero] at hfiz
    rw [complexFibreOriginalLineCoefficient, dif_pos hi] at hfiz
    exact hfiz
  · rintro rfl
    exact complexFibreIntegratedScalarEnergy_zero 𝔛 P A H

theorem complexFibreIntegratedScalarEnergy_pos
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (hf : f ≠ 0) :
    0 < complexFibreIntegratedScalarEnergy 𝔛 P A H f :=
  lt_of_le_of_ne (complexFibreIntegratedScalarEnergy_nonneg 𝔛 P A H f)
    (fun h => hf ((complexFibreIntegratedScalarEnergy_eq_zero_iff 𝔛 P A H f).mp h.symm))

theorem complexFibreIntegratedScalarEnergy_smul
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (a : ℂ) (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreIntegratedScalarEnergy 𝔛 P A H (a • f) =
      Complex.normSq a * complexFibreIntegratedScalarEnergy 𝔛 P A H f := by
  unfold complexFibreIntegratedScalarEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have heq : complexFibreSupportedScalarEnergyDensity 𝔛 P A H (a • f) i =
      fun z => Complex.normSq a *
        complexFibreSupportedScalarEnergyDensity 𝔛 P A H f i z := by
    funext z
    unfold complexFibreSupportedScalarEnergyDensity complexFibreLineScalarEnergyDensity
    rw [complexFibreOriginalLineCoefficient_smul, Complex.normSq_mul]
    ring
  rw [heq, integral_const_mul]

end ArithCoh.Archimedean.AtlasPort