module

public import RequestProject.Archimedean.ComplexFibreLineL2Pairing
public import RequestProject.Archimedean.ComplexFibreGradedLineDolbeault
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The L² Hodge inner product on holomorphic sections (M5)

For a complex embedding σ of the number field K and a line bundle L on the
arithmetic curve C, the Dolbeault H⁰ — the kernel of the global ∂̄-map on
smooth sections — carries the L² inner product obtained by restricting the
integrated Hermitian pairing.

This is the archimedean metric input for the Faltings height h_F: the L²
(Hodge) metric on H⁰(X_σ, ω). The normalization (choice of finite frame
partition P and smooth coefficient metric H) is pinned once in
docs/DRR_PARSHIN_STATUS.md per the roadmap; no Quillen metric is used
(decision A).

The positive-definiteness is the analytic heart: a holomorphic section with
vanishing L² norm vanishes everywhere, via the pointwise positivity
detection for the L² density and continuity.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance m5HodgePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Holomorphic sections: the kernel of the global ∂̄-map on smooth sections.
This is the Dolbeault H⁰ as a concrete submodule. -/
def m5HolomorphicSections :
    Submodule ℂ (complexFibreSmoothLineZeroSubmodule C σ hSmooth L) :=
  LinearMap.ker (complexFibreGlobalLineDbar C σ hSmooth L)

/-- The L² Hodge inner product on holomorphic sections, by restriction of the
integrated Hermitian pairing. -/
def m5HodgeInner
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : m5HolomorphicSections C σ hSmooth L) : ℂ :=
  complexFibreLineL2Pairing C σ hSmooth L P H f.val g.val

/-- Conjugate symmetry. -/
theorem m5HodgeInner_conj_symm
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : m5HolomorphicSections C σ hSmooth L) :
    conj (m5HodgeInner C σ hSmooth L P H f g) =
      m5HodgeInner C σ hSmooth L P H g f :=
  complexFibreLineL2Pairing_conj_symm C σ hSmooth L P H f.val g.val

/-- Additivity in the second argument. -/
theorem m5HodgeInner_add_right
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g k : m5HolomorphicSections C σ hSmooth L) :
    m5HodgeInner C σ hSmooth L P H f (g + k) =
      m5HodgeInner C σ hSmooth L P H f g + m5HodgeInner C σ hSmooth L P H f k := by
  show complexFibreLineL2Pairing C σ hSmooth L P H f.val (g + k).val = _
  rw [AddSubmonoid.coe_add]
  exact complexFibreLineL2Pairing_add_right C σ hSmooth L P H f.val g.val k.val

/-- Linearity in the second argument. -/
theorem m5HodgeInner_smul_right
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : m5HolomorphicSections C σ hSmooth L) (a : ℂ) :
    m5HodgeInner C σ hSmooth L P H f (a • g) =
      a * m5HodgeInner C σ hSmooth L P H f g := by
  show complexFibreLineL2Pairing C σ hSmooth L P H f.val (a • g).val = _
  rw [Submodule.coe_smul]
  exact complexFibreLineL2Pairing_smul_right C σ hSmooth L P H f.val g.val a

/-- Additivity in the first argument, via conjugate symmetry. -/
theorem m5HodgeInner_add_left
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g k : m5HolomorphicSections C σ hSmooth L) :
    m5HodgeInner C σ hSmooth L P H (f + g) k =
      m5HodgeInner C σ hSmooth L P H f k + m5HodgeInner C σ hSmooth L P H g k := by
  have hsymm := complexFibreLineL2Pairing_conj_symm C σ hSmooth L P H
  unfold m5HodgeInner
  rw [Submodule.coe_add]
  have e1 : complexFibreLineL2Pairing C σ hSmooth L P H (f.val + g.val) k.val =
      starRingEnd ℂ (complexFibreLineL2Pairing C σ hSmooth L P H k.val (f.val + g.val)) :=
    (hsymm k.val (f.val + g.val)).symm
  rw [e1, complexFibreLineL2Pairing_add_right, map_add,
    hsymm k.val f.val, hsymm k.val g.val]

/-- Conjugate-linearity in the first argument. -/
theorem m5HodgeInner_smul_left
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : m5HolomorphicSections C σ hSmooth L) (a : ℂ) :
    m5HodgeInner C σ hSmooth L P H (a • f) g =
      (starRingEnd ℂ) a * m5HodgeInner C σ hSmooth L P H f g := by
  have hsymm := complexFibreLineL2Pairing_conj_symm C σ hSmooth L P H
  unfold m5HodgeInner
  rw [Submodule.coe_smul]
  have e1 : complexFibreLineL2Pairing C σ hSmooth L P H (a • f.val) g.val =
      starRingEnd ℂ (complexFibreLineL2Pairing C σ hSmooth L P H g.val (a • f.val)) :=
    (hsymm g.val (a • f.val)).symm
  rw [e1, complexFibreLineL2Pairing_smul_right, map_mul, hsymm g.val f.val]

/-- The real part of the diagonal is nonnegative. -/
theorem m5HodgeInner_self_re_nonneg
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : m5HolomorphicSections C σ hSmooth L) :
    0 ≤ (m5HodgeInner C σ hSmooth L P H f f).re := by
  rw [show m5HodgeInner C σ hSmooth L P H f f =
    complexFibreLineL2Pairing C σ hSmooth L P H f.val f.val from rfl,
    complexFibreLineL2Pairing_self_re]
  apply Finset.sum_nonneg
  intro i _
  apply integral_nonneg
  intro z
  exact complexFibreLineL2Density_self_re_nonneg C σ hSmooth L P H f.val i z

/-- Positive-definiteness: a holomorphic section with vanishing L² norm is zero.
This is the analytic core of the Hodge metric. -/
theorem m5HodgeInner_pos_def
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : m5HolomorphicSections C σ hSmooth L)
    (hf : m5HodgeInner C σ hSmooth L P H f f = 0) : f = 0 := by
  by_contra hne
  have hne' : f.val ≠ 0 := fun h => hne (Subtype.ext h)
  obtain ⟨i, z₀, hpos⟩ :=
    complexFibreLineL2Density_self_pos_somewhere C σ hSmooth L P H f.val hne'
  -- The real density in chart i.
  set g : ℂ → ℝ :=
    fun z => (complexFibreLineL2Density C σ hSmooth L P H f.val f.val i z).re with hg
  have hcont : Continuous g :=
    Complex.continuous_re.comp
      (complexFibreLineL2Density_continuous C σ hSmooth L P H f.val f.val i)
  have hnn : (0 : ℂ → ℝ) ≤ g :=
    fun z => complexFibreLineL2Density_self_re_nonneg C σ hSmooth L P H f.val i z
  have hint : Integrable g MeasureTheory.volume :=
    (complexFibreLineL2Density_integrable C σ hSmooth L P H f.val f.val i).re
  have hpos' : g z₀ ≠ 0 := ne_of_gt hpos
  have hint_pos : 0 < ∫ z, g z ∂MeasureTheory.volume :=
    integral_pos_of_integrable_nonneg_nonzero hcont hint hnn hpos'
  -- The real part of the pairing is the sum of chart integrals.
  have hre : (m5HodgeInner C σ hSmooth L P H f f).re =
      ∑ j : P.frames, ∫ z,
        (complexFibreLineL2Density C σ hSmooth L P H f.val f.val j z).re
        ∂MeasureTheory.volume := by
    show (complexFibreLineL2Pairing C σ hSmooth L P H f.val f.val).re = _
    exact complexFibreLineL2Pairing_self_re C σ hSmooth L P H f.val
  -- The i-th summand is positive; all are nonnegative.
  have hsum_pos : 0 < ∑ j : P.frames, ∫ z,
      (complexFibreLineL2Density C σ hSmooth L P H f.val f.val j z).re
      ∂MeasureTheory.volume := by
    apply Finset.sum_pos'
    · intro j _
      apply integral_nonneg
      intro z
      exact complexFibreLineL2Density_self_re_nonneg C σ hSmooth L P H f.val j z
    · exact ⟨i, Finset.mem_univ i, hint_pos⟩
  -- hf : m5HodgeInner ... f f = 0, so its real part is 0; hre says re = sum.
  have hrezero : (∑ j : P.frames, ∫ z,
      (complexFibreLineL2Density C σ hSmooth L P H f.val f.val j z).re
      ∂MeasureTheory.volume) = 0 := by
    have h1 : (m5HodgeInner C σ hSmooth L P H f f).re = 0 := by
      rw [hf]
      exact Complex.zero_re
    rw [hre] at h1
    exact h1
  linarith

/-- The Hodge pairing is positive-definite: vanishing diagonal forces vanishing. -/
theorem m5HodgeInner_eq_zero_iff
    (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f : m5HolomorphicSections C σ hSmooth L) :
    m5HodgeInner C σ hSmooth L P H f f = 0 ↔ f = 0 := by
  constructor
  · exact m5HodgeInner_pos_def C σ hSmooth L P H f
  · intro h
    rw [h]
    have h0 : m5HodgeInner C σ hSmooth L P H 0 0 =
        m5HodgeInner C σ hSmooth L P H 0 ((0 : ℂ) • (0 : m5HolomorphicSections C σ hSmooth L)) := by
      rw [smul_zero]
    rw [h0, m5HodgeInner_smul_right]
    simp

end ArithCoh.Archimedean
