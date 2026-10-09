module

public import RequestProject.Archimedean.ComplexFibrePartitionFormTest
public import RequestProject.Archimedean.ComplexFibreIntegratedFiniteNorms

/-!
# Reconstruction of genuine one-forms from their finite partition coordinates

The transition multiplier includes the conjugate of the actual chart derivative.
The reconstruction follows from the actual form descent law and partition sum.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance finiteFormReconstructionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- The genuine anti-complex coefficient transition. -/
def complexFibreFormFrameCoefficient
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℂ :=
  complexFibreLineFrameCoefficient C σ hSmooth L i j z *
    star (deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)) z)

theorem complexFibreFormFrameCoefficient_eq_zero_off_overlap
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∉ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreFormFrameCoefficient C σ hSmooth L i j z = 0 := by
  simp only [complexFibreFormFrameCoefficient,
    complexFibreLineFrameCoefficient_eq_zero_off_overlap C σ hSmooth L i j z hz, zero_mul]

theorem complexFibreFormFrameCoefficient_continuousOn
    (i j : ComplexFibreLineFrameChartIndex C σ L) :
    ContinuousOn (complexFibreFormFrameCoefficient C σ hSmooth L i j)
      ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)).source :=
  (complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L i j).continuousOn.mul
    (((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i j).deriv).continuousOn.star)

theorem complexFibrePartitionFormTest_transport
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (j : P.frames)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    complexFibreFormFrameCoefficient C σ hSmooth L i j.val z *
        complexFibrePartitionFormTest C σ hSmooth L P j f
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j.val)) z) =
      P.weight j ((complexFibreLineFrameChart C σ hSmooth L i).symm z) •
        f.val i ⟨z, hz, mem_univ _⟩ 1 := by
  classical
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let p := (φ i).symm z
  by_cases hpj : p ∈ (φ j.val).source
  · have hzj : (φ j.val) p ∈ (φ j.val).target := (φ j.val).map_source hpj
    have hleft : (φ j.val).symm ((φ j.val) p) = p := (φ j.val).left_inv hpj
    have hzij : z ∈ ((φ i).symm.trans (φ j.val)).source := ⟨hz, hpj⟩
    have hf := complexFibreLine01Coefficient_overlap C σ hSmooth L
      (complexFibreOpenLineOneTopEquiv C σ hSmooth L f) i j.val z hzij
    change f.val i ⟨z, hz, mem_univ _⟩ 1 =
      complexFibreLineFrameCoefficient C σ hSmooth L i j.val z *
        (f.val j.val ⟨(φ j.val) p, hzj, mem_univ _⟩ 1 *
          star (deriv ((φ i).symm.trans (φ j.val)) z)) at hf
    change complexFibreFormFrameCoefficient C σ hSmooth L i j.val z *
        complexFibrePartitionFormTest C σ hSmooth L P j f ((φ j.val) p) =
      P.weight j p • f.val i ⟨z, hz, mem_univ _⟩ 1
    rw [complexFibrePartitionFormTest_apply C σ hSmooth L P j f hzj, hleft, hf]
    simp only [complexFibreFormFrameCoefficient, Complex.real_smul]
    ring
  · have hzij : z ∉ ((φ i).symm.trans (φ j.val)).source := fun h => hpj h.2
    have hg := complexFibreFormFrameCoefficient_eq_zero_off_overlap C σ hSmooth L
      i j.val z hzij
    have hw : P.weight j p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hpj (P.support j h))
    change complexFibreFormFrameCoefficient C σ hSmooth L i j.val z * _ =
      P.weight j p • _
    rw [hg, hw, zero_mul, zero_smul]

theorem complexFibreFiniteFormCoefficient_reconstruct
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    f.val i ⟨z, hz, mem_univ _⟩ 1 =
      ∑ j : P.frames, complexFibreFormFrameCoefficient C σ hSmooth L i j.val z *
        complexFibrePartitionFormTest C σ hSmooth L P j f
          (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j.val)) z) := by
  classical
  calc
    _ = ∑ j : P.frames,
        P.weight j ((complexFibreLineFrameChart C σ hSmooth L i).symm z) •
          f.val i ⟨z, hz, mem_univ _⟩ 1 := by
      rw [← Finset.sum_smul, P.sum_one, one_smul]
    _ = _ := Finset.sum_congr rfl (fun j _ =>
      (complexFibrePartitionFormTest_transport C σ hSmooth L P f i j hz).symm)

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- Literal degree-one energy density; the area factor cancels in degree one. -/
def complexFibreSupportedFormEnergyDensity
    (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤)
    (i : P.frames) (z : ℂ) : ℝ :=
  complexFibrePartitionChartWeight C σ hSmooth L P i z *
    (H.weight i.val z * Complex.normSq
      (complexFibreOriginalFormCoefficient C σ hSmooth L f i.val z))

theorem complexFibreSupportedFormEnergyDensity_integrable
    (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) (i : P.frames) :
    Integrable (complexFibreSupportedFormEnergyDensity C σ hSmooth L P H f i) := by
  have hd : complexFibreSupportedFormPairingDensity C σ hSmooth L P H f f i =
      fun z => (complexFibreSupportedFormEnergyDensity C σ hSmooth L P H f i z : ℂ) := by
    funext z
    simp only [complexFibreSupportedFormPairingDensity, complexFibreSupportedFormEnergyDensity,
      Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, mul_assoc]
  have h := complexFibreSupportedFormPairingDensity_integrable C σ hSmooth L P H f f i
  rw [hd] at h
  exact h.re

theorem complexFibreSupportedFormEnergyDensity_nonneg
    (f : complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤) (i : P.frames) (z : ℂ) :
    0 ≤ complexFibreSupportedFormEnergyDensity C σ hSmooth L P H f i z := by
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · exact mul_nonneg (complexFibrePartitionChartWeight_nonneg C σ hSmooth L P i z)
      (mul_nonneg (H.positive i.val z hz).le (Complex.normSq_nonneg _))
  · simp only [complexFibreSupportedFormEnergyDensity, complexFibrePartitionChartWeight,
      if_neg hz, zero_mul, le_refl]

/-- The original all-form carrier, with the direction used by norm comparison. -/
def complexFibreFormEnergySectionEquiv :
    ComplexFibreFormEnergySection C σ hSmooth L P H ≃ₗ[ℂ]
      complexFibreOpenSmoothLineOneSubmodule C σ hSmooth L ⊤ :=
  (complexFibreFormEnergySectionOfSmooth C σ hSmooth L P H).symm

theorem complexFibreFormEnergySection_norm_sq
    (f : ComplexFibreFormEnergySection C σ hSmooth L P H) :
    ‖f‖ ^ 2 = complexFibreIntegratedFormEnergy C σ hSmooth L P H
      (complexFibreFormEnergySectionEquiv C σ hSmooth L P H f) := by
  have h := complexFibreSmoothFormToL2_norm_sq C σ hSmooth L P H
    (complexFibreFormEnergySectionEquiv C σ hSmooth L P H f)
  simpa only [complexFibreSmoothFormToL2, LinearMap.comp_apply,
    LinearIsometry.coe_toLinearMap, complexFibreFormEnergySectionEquiv,
    LinearEquiv.apply_symm_apply, LinearIsometry.norm_map] using h

theorem complexFibreFormL2Embedding_denseRange :
    DenseRange (complexFibreFormL2Embedding C σ hSmooth L P H) :=
  complexFibreLineOneL2ToHilbert_denseRange C σ hSmooth L P H

end ArithCoh.Archimedean
