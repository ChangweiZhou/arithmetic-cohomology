module

public import RequestProject.Jorgenson.Surface.AtlasPort.LineEnergyDefinite
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Defs

/-!
# The actual integrated Hermitian pairing

The finite chart sum integrates the original section coefficients against the
constructed area density and Hermitian metric. All mixed summands are proved
integrable. Its diagonal equals the literal positive definite scalar energy;
conjugate symmetry and conjugate linearity give an actual inner product core.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory Filter

open scoped Topology ComplexConjugate

namespace ArithCoh.Archimedean.AtlasPort

theorem chartSupportedComplexProduct_continuous {Ω : Opens ℂ} {ψ : ℂ → ℝ} {q : ℂ → ℂ}
    (hψ : Continuous ψ) (hs : tsupport ψ ⊆ Ω) (hq : ContinuousOn q Ω) :
    Continuous (fun z => ψ z • q z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z ∈ tsupport ψ
  · exact hψ.continuousAt.smul (hq.continuousAt (Ω.isOpen.mem_nhds (hs hz)))
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    exact (notMem_tsupport_iff_eventuallyEq.mp hz).mono (fun y hy => by
      change ψ y = 0 at hy
      simp only [hy, zero_smul])

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


theorem complexFibreOriginalLineCoefficient_add
    (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : 𝔛.ι) (z : ℂ) :
    complexFibreOriginalLineCoefficient 𝔛 (f + g) i z =
      complexFibreOriginalLineCoefficient 𝔛 f i z +
        complexFibreOriginalLineCoefficient 𝔛 g i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · simp only [complexFibreOriginalLineCoefficient, dif_pos hz]
    rfl
  · simp only [complexFibreOriginalLineCoefficient, dif_neg hz, add_zero]

def complexFibreSupportedLinePairingDensity
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (i : P.frames) (z : ℂ) : ℂ :=
  complexFibrePartitionChartWeight 𝔛 P i z •
    ((A.weight i.val z * H.weight i.val z : ℝ) *
      star (complexFibreOriginalLineCoefficient 𝔛 f i.val z) *
      complexFibreOriginalLineCoefficient 𝔛 g i.val z)

theorem complexFibreSupportedLinePairingDensity_continuous
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : P.frames) :
    Continuous (complexFibreSupportedLinePairingDensity 𝔛 P A H f g i) := by
  apply chartSupportedComplexProduct_continuous
    (Ω := complexFibreLineFrameTarget 𝔛 i.val)
    (complexFibrePartitionChartWeight_contDiff 𝔛 P i).continuous
    ((complexFibrePartitionChartWeight_tsupport 𝔛 P i).trans
      (complexFibrePartitionChartCompact_subset 𝔛 P i))
  exact ((Complex.continuous_ofReal.comp_continuousOn
    ((A.smooth i.val).continuousOn.mul (H.smooth i.val).continuousOn)).mul
      (continuous_star.comp_continuousOn
        (complexFibreOriginalLineCoefficient_continuousOn 𝔛 f i.val))).mul
          (complexFibreOriginalLineCoefficient_continuousOn 𝔛 g i.val)

theorem complexFibreSupportedLinePairingDensity_hasCompactSupport
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : P.frames) :
    HasCompactSupport (complexFibreSupportedLinePairingDensity 𝔛 P A H f g i) :=
  (complexFibrePartitionChartWeight_hasCompactSupport 𝔛 P i).smul_right

theorem complexFibreSupportedLinePairingDensity_integrable
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : P.frames) :
    Integrable (complexFibreSupportedLinePairingDensity 𝔛 P A H f g i) :=
  (complexFibreSupportedLinePairingDensity_continuous 𝔛 P A H f g i).integrable_of_hasCompactSupport
    (complexFibreSupportedLinePairingDensity_hasCompactSupport 𝔛 P A H f g i)

theorem complexFibreSupportedLinePairingDensity_self
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : P.frames) (z : ℂ) :
    complexFibreSupportedLinePairingDensity 𝔛 P A H f f i z =
      (complexFibreSupportedScalarEnergyDensity 𝔛 P A H f i z : ℂ) := by
  unfold complexFibreSupportedLinePairingDensity complexFibreSupportedScalarEnergyDensity
    complexFibreLineScalarEnergyDensity
  simp only [Complex.real_smul, Complex.ofReal_mul]
  let a := complexFibreOriginalLineCoefficient 𝔛 f i.val z
  have hself : star a * a = (Complex.normSq a : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  change _ = _ * (_ * (_ * (Complex.normSq a : ℂ)))
  rw [← hself]
  ring

def complexFibreIntegratedLinePairing
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) : ℂ :=
  ∑ i : P.frames, ∫ z, complexFibreSupportedLinePairingDensity 𝔛 P A H f g i z

theorem complexFibreIntegratedLinePairing_self
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreIntegratedLinePairing 𝔛 P A H f f =
      (complexFibreIntegratedScalarEnergy 𝔛 P A H f : ℂ) := by
  unfold complexFibreIntegratedLinePairing complexFibreIntegratedScalarEnergy
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [complexFibreSupportedLinePairingDensity_self]
  exact integral_complex_ofReal

theorem complexFibreIntegratedLinePairing_conj_symm
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    star (complexFibreIntegratedLinePairing 𝔛 P A H g f) =
      complexFibreIntegratedLinePairing 𝔛 P A H f g := by
  unfold complexFibreIntegratedLinePairing
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hc := integral_conj
    (f := complexFibreSupportedLinePairingDensity 𝔛 P A H g f i) (μ := volume)
  change (∫ z, star (complexFibreSupportedLinePairingDensity 𝔛 P A H g f i z)) =
    star (∫ z, complexFibreSupportedLinePairingDensity 𝔛 P A H g f i z) at hc
  rw [← hc]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => by
    simp only [complexFibreSupportedLinePairingDensity, Complex.real_smul,
      Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring)

theorem complexFibreIntegratedLinePairing_add_left
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g h : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) :
    complexFibreIntegratedLinePairing 𝔛 P A H (f + g) h =
      complexFibreIntegratedLinePairing 𝔛 P A H f h +
        complexFibreIntegratedLinePairing 𝔛 P A H g h := by
  unfold complexFibreIntegratedLinePairing
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have heq : complexFibreSupportedLinePairingDensity 𝔛 P A H (f + g) h i =
      fun z => complexFibreSupportedLinePairingDensity 𝔛 P A H f h i z +
        complexFibreSupportedLinePairingDensity 𝔛 P A H g h i z := by
    funext z
    simp only [complexFibreSupportedLinePairingDensity, Complex.real_smul,
      complexFibreOriginalLineCoefficient_add, star_add]
    ring
  rw [heq, integral_add
    (complexFibreSupportedLinePairingDensity_integrable 𝔛 P A H f h i)
    (complexFibreSupportedLinePairingDensity_integrable 𝔛 P A H g h i)]

theorem complexFibreIntegratedLinePairing_smul_left
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (a : ℂ) :
    complexFibreIntegratedLinePairing 𝔛 P A H (a • f) g =
      star a * complexFibreIntegratedLinePairing 𝔛 P A H f g := by
  unfold complexFibreIntegratedLinePairing
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have heq : complexFibreSupportedLinePairingDensity 𝔛 P A H (a • f) g i =
      fun z => star a * complexFibreSupportedLinePairingDensity 𝔛 P A H f g i z := by
    funext z
    simp only [complexFibreSupportedLinePairingDensity, Complex.real_smul,
      complexFibreOriginalLineCoefficient_smul, star_mul]
    ring
  rw [heq, integral_const_mul]

def complexFibreIntegratedLineInnerProductCore
    (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) :
    InnerProductSpace.Core ℂ (complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) where
  inner := complexFibreIntegratedLinePairing 𝔛 P A H
  conj_inner_symm := complexFibreIntegratedLinePairing_conj_symm 𝔛 P A H
  re_inner_nonneg f := by
    rw [complexFibreIntegratedLinePairing_self]
    exact complexFibreIntegratedScalarEnergy_nonneg 𝔛 P A H f
  add_left := complexFibreIntegratedLinePairing_add_left 𝔛 P A H
  smul_left := complexFibreIntegratedLinePairing_smul_left 𝔛 P A H
  definite f hf := by
    rw [complexFibreIntegratedLinePairing_self, Complex.ofReal_eq_zero] at hf
    exact (complexFibreIntegratedScalarEnergy_eq_zero_iff 𝔛 P A H f).mp hf

end ArithCoh.Archimedean.AtlasPort