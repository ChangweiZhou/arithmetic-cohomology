module

public import RequestProject.Archimedean.ComplexFibreLineEnergyDefinite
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

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology ComplexConjugate

namespace ArithCoh.Archimedean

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

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance integratedLinePairingPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

theorem complexFibreOriginalLineCoefficient_add
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    complexFibreOriginalLineCoefficient C σ hSmooth L (f + g) i z =
      complexFibreOriginalLineCoefficient C σ hSmooth L f i z +
        complexFibreOriginalLineCoefficient C σ hSmooth L g i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target
  · simp only [complexFibreOriginalLineCoefficient, dif_pos hz]
    rfl
  · simp only [complexFibreOriginalLineCoefficient, dif_neg hz, add_zero]

def complexFibreSupportedLinePairingDensity
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : P.frames) (z : ℂ) : ℂ :=
  complexFibrePartitionChartWeight C σ hSmooth L P i z •
    ((A.weight i.val z * H.weight i.val z : ℝ) *
      star (complexFibreOriginalLineCoefficient C σ hSmooth L f i.val z) *
      complexFibreOriginalLineCoefficient C σ hSmooth L g i.val z)

theorem complexFibreSupportedLinePairingDensity_continuous
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) :
    Continuous (complexFibreSupportedLinePairingDensity C σ hSmooth L P A H f g i) := by
  apply chartSupportedComplexProduct_continuous
    (Ω := complexFibreLineFrameTarget C σ hSmooth L i.val)
    (complexFibrePartitionChartWeight_contDiff C σ hSmooth L P i).continuous
    ((complexFibrePartitionChartWeight_tsupport C σ hSmooth L P i).trans
      (complexFibrePartitionChartCompact_subset C σ hSmooth L P i))
  exact ((Complex.continuous_ofReal.comp_continuousOn
    ((A.smooth i.val).continuousOn.mul (H.smooth i.val).continuousOn)).mul
      (continuous_star.comp_continuousOn
        (complexFibreOriginalLineCoefficient_continuousOn C σ hSmooth L f i.val))).mul
          (complexFibreOriginalLineCoefficient_continuousOn C σ hSmooth L g i.val)

theorem complexFibreSupportedLinePairingDensity_hasCompactSupport
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) :
    HasCompactSupport (complexFibreSupportedLinePairingDensity C σ hSmooth L P A H f g i) :=
  (complexFibrePartitionChartWeight_hasCompactSupport C σ hSmooth L P i).smul_right

theorem complexFibreSupportedLinePairingDensity_integrable
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) :
    Integrable (complexFibreSupportedLinePairingDensity C σ hSmooth L P A H f g i) :=
  (complexFibreSupportedLinePairingDensity_continuous C σ hSmooth L P A H f g i).integrable_of_hasCompactSupport
    (complexFibreSupportedLinePairingDensity_hasCompactSupport C σ hSmooth L P A H f g i)

theorem complexFibreSupportedLinePairingDensity_self
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) (z : ℂ) :
    complexFibreSupportedLinePairingDensity C σ hSmooth L P A H f f i z =
      (complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i z : ℂ) := by
  unfold complexFibreSupportedLinePairingDensity complexFibreSupportedScalarEnergyDensity
    complexFibreLineScalarEnergyDensity
  simp only [Complex.real_smul, Complex.ofReal_mul]
  let a := complexFibreOriginalLineCoefficient C σ hSmooth L f i.val z
  have hself : star a * a = (Complex.normSq a : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj]
  change _ = _ * (_ * (_ * (Complex.normSq a : ℂ)))
  rw [← hself]
  ring

def complexFibreIntegratedLinePairing
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) : ℂ :=
  ∑ i : P.frames, ∫ z, complexFibreSupportedLinePairingDensity C σ hSmooth L P A H f g i z

theorem complexFibreIntegratedLinePairing_self
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedLinePairing C σ hSmooth L P A H f f =
      (complexFibreIntegratedScalarEnergy C σ hSmooth L P A H f : ℂ) := by
  unfold complexFibreIntegratedLinePairing complexFibreIntegratedScalarEnergy
  rw [Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [complexFibreSupportedLinePairingDensity_self]
  exact integral_complex_ofReal

theorem complexFibreIntegratedLinePairing_conj_symm
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    star (complexFibreIntegratedLinePairing C σ hSmooth L P A H g f) =
      complexFibreIntegratedLinePairing C σ hSmooth L P A H f g := by
  unfold complexFibreIntegratedLinePairing
  rw [star_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hc := integral_conj
    (f := complexFibreSupportedLinePairingDensity C σ hSmooth L P A H g f i) (μ := volume)
  change (∫ z, star (complexFibreSupportedLinePairingDensity C σ hSmooth L P A H g f i z)) =
    star (∫ z, complexFibreSupportedLinePairingDensity C σ hSmooth L P A H g f i z) at hc
  rw [← hc]
  apply integral_congr_ae
  exact Eventually.of_forall (fun z => by
    simp only [complexFibreSupportedLinePairingDensity, Complex.real_smul,
      Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_conj]
    ring)

theorem complexFibreIntegratedLinePairing_add_left
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g h : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedLinePairing C σ hSmooth L P A H (f + g) h =
      complexFibreIntegratedLinePairing C σ hSmooth L P A H f h +
        complexFibreIntegratedLinePairing C σ hSmooth L P A H g h := by
  unfold complexFibreIntegratedLinePairing
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have heq : complexFibreSupportedLinePairingDensity C σ hSmooth L P A H (f + g) h i =
      fun z => complexFibreSupportedLinePairingDensity C σ hSmooth L P A H f h i z +
        complexFibreSupportedLinePairingDensity C σ hSmooth L P A H g h i z := by
    funext z
    simp only [complexFibreSupportedLinePairingDensity, Complex.real_smul,
      complexFibreOriginalLineCoefficient_add, star_add]
    ring
  rw [heq, integral_add
    (complexFibreSupportedLinePairingDensity_integrable C σ hSmooth L P A H f h i)
    (complexFibreSupportedLinePairingDensity_integrable C σ hSmooth L P A H g h i)]

theorem complexFibreIntegratedLinePairing_smul_left
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (a : ℂ) :
    complexFibreIntegratedLinePairing C σ hSmooth L P A H (a • f) g =
      star a * complexFibreIntegratedLinePairing C σ hSmooth L P A H f g := by
  unfold complexFibreIntegratedLinePairing
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have heq : complexFibreSupportedLinePairingDensity C σ hSmooth L P A H (a • f) g i =
      fun z => star a * complexFibreSupportedLinePairingDensity C σ hSmooth L P A H f g i z := by
    funext z
    simp only [complexFibreSupportedLinePairingDensity, Complex.real_smul,
      complexFibreOriginalLineCoefficient_smul, star_mul]
    ring
  rw [heq, integral_const_mul]

def complexFibreIntegratedLineInnerProductCore
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) :
    InnerProductSpace.Core ℂ (complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) where
  inner := complexFibreIntegratedLinePairing C σ hSmooth L P A H
  conj_inner_symm := complexFibreIntegratedLinePairing_conj_symm C σ hSmooth L P A H
  re_inner_nonneg f := by
    rw [complexFibreIntegratedLinePairing_self]
    exact complexFibreIntegratedScalarEnergy_nonneg C σ hSmooth L P A H f
  add_left := complexFibreIntegratedLinePairing_add_left C σ hSmooth L P A H
  smul_left := complexFibreIntegratedLinePairing_smul_left C σ hSmooth L P A H
  definite f hf := by
    rw [complexFibreIntegratedLinePairing_self, Complex.ofReal_eq_zero] at hf
    exact (complexFibreIntegratedScalarEnergy_eq_zero_iff C σ hSmooth L P A H f).mp hf

end ArithCoh.Archimedean
