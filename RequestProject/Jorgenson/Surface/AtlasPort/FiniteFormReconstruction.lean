module

public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionFormTest
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedFiniteNorms

/-!
# Reconstruction of genuine one-forms from their finite partition coordinates

The transition multiplier includes the conjugate of the actual chart derivative.
The reconstruction follows from the actual form descent law and partition sum.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Manifold Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- The genuine anti-complex coefficient transition. -/
def complexFibreFormFrameCoefficient
    (i j : 𝔛.ι) (z : ℂ) : ℂ :=
  complexFibreLineFrameCoefficient 𝔛 i j z *
    star (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)) z)

theorem complexFibreFormFrameCoefficient_eq_zero_off_overlap
    (i j : 𝔛.ι) (z : ℂ)
    (hz : z ∉ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    complexFibreFormFrameCoefficient 𝔛 i j z = 0 := by
  simp only [complexFibreFormFrameCoefficient,
    complexFibreLineFrameCoefficient_eq_zero_off_overlap 𝔛 i j z hz, zero_mul]

theorem complexFibreFormFrameCoefficient_continuousOn
    (i j : 𝔛.ι) :
    ContinuousOn (complexFibreFormFrameCoefficient 𝔛 i j)
      ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)).source :=
  (complexFibreLineFrameCoefficient_analyticOnNhd 𝔛 i j).continuousOn.mul
    (((complexFibreLineFrameChart_transition_analyticOnNhd 𝔛 i j).deriv).continuousOn.star)

theorem complexFibrePartitionFormTest_transport
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) (j : P.frames)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreFormFrameCoefficient 𝔛 i j.val z *
        complexFibrePartitionFormTest 𝔛 P j f
          (((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j.val)) z) =
      P.weight j ((complexFibreLineFrameChart 𝔛 i).symm z) •
        f.val i ⟨z, hz, mem_univ _⟩ 1 := by
  classical
  let φ := complexFibreLineFrameChart 𝔛
  let p := (φ i).symm z
  by_cases hpj : p ∈ (φ j.val).source
  · have hzj : (φ j.val) p ∈ (φ j.val).target := (φ j.val).map_source hpj
    have hleft : (φ j.val).symm ((φ j.val) p) = p := (φ j.val).left_inv hpj
    have hzij : z ∈ ((φ i).symm.trans (φ j.val)).source := ⟨hz, hpj⟩
    have hf := complexFibreLine01Coefficient_overlap 𝔛
      (complexFibreOpenLineOneTopEquiv 𝔛 f) i j.val z hzij
    change f.val i ⟨z, hz, mem_univ _⟩ 1 =
      complexFibreLineFrameCoefficient 𝔛 i j.val z *
        (f.val j.val ⟨(φ j.val) p, hzj, mem_univ _⟩ 1 *
          star (deriv ((φ i).symm.trans (φ j.val)) z)) at hf
    change complexFibreFormFrameCoefficient 𝔛 i j.val z *
        complexFibrePartitionFormTest 𝔛 P j f ((φ j.val) p) =
      P.weight j p • f.val i ⟨z, hz, mem_univ _⟩ 1
    rw [complexFibrePartitionFormTest_apply 𝔛 P j f hzj, hleft, hf]
    simp only [complexFibreFormFrameCoefficient, Complex.real_smul]
    ring
  · have hzij : z ∉ ((φ i).symm.trans (φ j.val)).source := fun h => hpj h.2
    have hg := complexFibreFormFrameCoefficient_eq_zero_off_overlap 𝔛
      i j.val z hzij
    have hw : P.weight j p = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hpj (P.support j h))
    change complexFibreFormFrameCoefficient 𝔛 i j.val z * _ =
      P.weight j p • _
    rw [hg, hw, zero_mul, zero_smul]

theorem complexFibreFiniteFormCoefficient_reconstruct
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    (i : 𝔛.ι)
    {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target) :
    f.val i ⟨z, hz, mem_univ _⟩ 1 =
      ∑ j : P.frames, complexFibreFormFrameCoefficient 𝔛 i j.val z *
        complexFibrePartitionFormTest 𝔛 P j f
          (((complexFibreLineFrameChart 𝔛 i).symm.trans
            (complexFibreLineFrameChart 𝔛 j.val)) z) := by
  classical
  calc
    _ = ∑ j : P.frames,
        P.weight j ((complexFibreLineFrameChart 𝔛 i).symm z) •
          f.val i ⟨z, hz, mem_univ _⟩ 1 := by
      rw [← Finset.sum_smul, P.sum_one, one_smul]
    _ = _ := Finset.sum_congr rfl (fun j _ =>
      (complexFibrePartitionFormTest_transport 𝔛 P f i j hz).symm)

variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- Literal degree-one energy density; the area factor cancels in degree one. -/
def complexFibreSupportedFormEnergyDensity
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤)
    (i : P.frames) (z : ℂ) : ℝ :=
  complexFibrePartitionChartWeight 𝔛 P i z *
    (H.weight i.val z * Complex.normSq
      (complexFibreOriginalFormCoefficient 𝔛 f i.val z))

theorem complexFibreSupportedFormEnergyDensity_integrable
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) (i : P.frames) :
    Integrable (complexFibreSupportedFormEnergyDensity 𝔛 P H f i) := by
  have hd : complexFibreSupportedFormPairingDensity 𝔛 P H f f i =
      fun z => (complexFibreSupportedFormEnergyDensity 𝔛 P H f i z : ℂ) := by
    funext z
    simp only [complexFibreSupportedFormPairingDensity, complexFibreSupportedFormEnergyDensity,
      Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, mul_assoc]
  have h := complexFibreSupportedFormPairingDensity_integrable 𝔛 P H f f i
  rw [hd] at h
  exact h.re

theorem complexFibreSupportedFormEnergyDensity_nonneg
    (f : complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤) (i : P.frames) (z : ℂ) :
    0 ≤ complexFibreSupportedFormEnergyDensity 𝔛 P H f i z := by
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i.val).target
  · exact mul_nonneg (complexFibrePartitionChartWeight_nonneg 𝔛 P i z)
      (mul_nonneg (H.positive i.val z hz).le (Complex.normSq_nonneg _))
  · simp only [complexFibreSupportedFormEnergyDensity, complexFibrePartitionChartWeight,
      if_neg hz, zero_mul, le_refl]

/-- The original all-form carrier, with the direction used by norm comparison. -/
def complexFibreFormEnergySectionEquiv :
    ComplexFibreFormEnergySection 𝔛 P H ≃ₗ[ℂ]
      complexFibreOpenSmoothLineOneSubmodule 𝔛 ⊤ :=
  (complexFibreFormEnergySectionOfSmooth 𝔛 P H).symm

theorem complexFibreFormEnergySection_norm_sq
    (f : ComplexFibreFormEnergySection 𝔛 P H) :
    ‖f‖ ^ 2 = complexFibreIntegratedFormEnergy 𝔛 P H
      (complexFibreFormEnergySectionEquiv 𝔛 P H f) := by
  have h := complexFibreSmoothFormToL2_norm_sq 𝔛 P H
    (complexFibreFormEnergySectionEquiv 𝔛 P H f)
  simpa only [complexFibreSmoothFormToL2, LinearMap.comp_apply,
    LinearIsometry.coe_toLinearMap, complexFibreFormEnergySectionEquiv,
    LinearEquiv.apply_symm_apply, LinearIsometry.norm_map] using h

theorem complexFibreFormL2Embedding_denseRange :
    DenseRange (complexFibreFormL2Embedding 𝔛 P H) :=
  complexFibreLineOneL2ToHilbert_denseRange 𝔛 P H

end ArithCoh.Archimedean.AtlasPort