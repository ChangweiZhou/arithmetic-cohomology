module

public import RequestProject.Archimedean.ComplexFibreIntegratedLineEnergy

/-! # Definiteness and complex homogeneity of actual integrated scalar energy -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineEnergyDefinitePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

@[simp] theorem complexFibreOriginalLineCoefficient_zero
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    complexFibreOriginalLineCoefficient C σ hSmooth L 0 i z = 0 := by
  classical
  simp [complexFibreOriginalLineCoefficient]

theorem complexFibreOriginalLineCoefficient_smul
    (a : ℂ) (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    complexFibreOriginalLineCoefficient C σ hSmooth L (a • f) i z =
      a * complexFibreOriginalLineCoefficient C σ hSmooth L f i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target
  · simp only [complexFibreOriginalLineCoefficient, dif_pos hz]
    rfl
  · simp only [complexFibreOriginalLineCoefficient, dif_neg hz, mul_zero]

@[simp] theorem complexFibreIntegratedScalarEnergy_zero
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) :
    complexFibreIntegratedScalarEnergy C σ hSmooth L P A H 0 = 0 := by
  simp [complexFibreIntegratedScalarEnergy, complexFibreSupportedScalarEnergyDensity,
    complexFibreLineScalarEnergyDensity]

theorem complexFibreIntegratedScalarEnergy_eq_zero_iff
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedScalarEnergy C σ hSmooth L P A H f = 0 ↔ f = 0 := by
  classical
  constructor
  · intro hzero
    have hsum : (∑ i : P.frames, ∫ z,
        complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i z) = 0 := hzero
    have hterm : ∀ i : P.frames, (∫ z,
        complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i z) = 0 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => integral_nonneg
        (complexFibreSupportedScalarEnergyDensity_nonneg C σ hSmooth L P A H f i))).mp hsum
      exact fun i => h i (Finset.mem_univ i)
    have hpoint : ∀ (i : P.frames) z,
        complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i z = 0 := by
      intro i z
      by_contra hne
      have hpos :=
        (complexFibreSupportedScalarEnergyDensity_continuous C σ hSmooth L P A H f i).integral_pos_of_hasCompactSupport_nonneg_nonzero
            (μ := volume)
            (complexFibreSupportedScalarEnergyDensity_hasCompactSupport C σ hSmooth L P A H f i)
            (complexFibreSupportedScalarEnergyDensity_nonneg C σ hSmooth L P A H f i) hne
      rw [hterm i] at hpos
      exact lt_irrefl _ hpos
    apply Subtype.ext
    funext i z
    change f.val i z = 0
    let φ := complexFibreLineFrameChart C σ hSmooth L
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
    have hψ : 0 < complexFibrePartitionChartWeight C σ hSmooth L P k w := by
      rw [complexFibrePartitionChartWeight_apply C σ hSmooth L P k hw]
      change 0 < P.weight k ((φ k.val).symm ((φ k.val) p))
      rw [(φ k.val).left_inv hpk]
      exact hk
    have hval := hpoint k w
    change complexFibrePartitionChartWeight C σ hSmooth L P k w *
      (A.weight k.val w * (H.weight k.val w *
        Complex.normSq (complexFibreOriginalLineCoefficient C σ hSmooth L f k.val w))) = 0 at hval
    have ha := (mul_eq_zero.mp hval).resolve_left hψ.ne'
    have hh := (mul_eq_zero.mp ha).resolve_left (A.positive k.val w hw).ne'
    have hn := (mul_eq_zero.mp hh).resolve_left (H.positive k.val w hw).ne'
    have hfkw : complexFibreOriginalLineCoefficient C σ hSmooth L f k.val w = 0 :=
      Complex.normSq_eq_zero.mp hn
    have hfiz := complexFibreOriginalLineCoefficient_transition C σ hSmooth L f i k.val
      (z := z.val) ⟨hi, hpk⟩
    rw [hfkw, mul_zero] at hfiz
    rw [complexFibreOriginalLineCoefficient, dif_pos hi] at hfiz
    exact hfiz
  · rintro rfl
    exact complexFibreIntegratedScalarEnergy_zero C σ hSmooth L P A H

theorem complexFibreIntegratedScalarEnergy_pos
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (hf : f ≠ 0) :
    0 < complexFibreIntegratedScalarEnergy C σ hSmooth L P A H f :=
  lt_of_le_of_ne (complexFibreIntegratedScalarEnergy_nonneg C σ hSmooth L P A H f)
    (fun h => hf ((complexFibreIntegratedScalarEnergy_eq_zero_iff C σ hSmooth L P A H f).mp h.symm))

theorem complexFibreIntegratedScalarEnergy_smul
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (a : ℂ) (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedScalarEnergy C σ hSmooth L P A H (a • f) =
      Complex.normSq a * complexFibreIntegratedScalarEnergy C σ hSmooth L P A H f := by
  unfold complexFibreIntegratedScalarEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have heq : complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H (a • f) i =
      fun z => Complex.normSq a *
        complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i z := by
    funext z
    unfold complexFibreSupportedScalarEnergyDensity complexFibreLineScalarEnergyDensity
    rw [complexFibreOriginalLineCoefficient_smul, Complex.normSq_mul]
    ring
  rw [heq, integral_const_mul]

end ArithCoh.Archimedean
