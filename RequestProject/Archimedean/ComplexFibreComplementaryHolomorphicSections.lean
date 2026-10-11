module

public import RequestProject.Archimedean.ComplexFibreHarmonicOneSmoothRepresentative

/-!
# Actual complementary holomorphic sections on the original full atlas

The carrier consists of holomorphic coefficients on the original line-frame
chart targets, with the proved geometric transition multiplier g_ij inverse
times the holomorphic chart derivative. Coefficients are extended by zero
outside their targets. No identification with the algebraic adjunction line
is included.

Metric conjugation of the constructed original harmonic form gives such a
global section. Holomorphy on every original chart follows from the positive
partition cover, local holomorphy, and the actual complementary covariance.
The map from harmonic one-forms is explicitly conjugate-linear.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance complementaryHolomorphicSectionsPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Actual complementary holomorphic coefficient sections. Every transition
uses the original frame coefficient and the derivative of its original chart
map; these data are not supplied as a separate cocycle. -/
def complexFibreComplementaryHolomorphicSectionSubmodule :
    Submodule ℂ (ComplexFibreLineFrameChartIndex C σ L → ℂ → ℂ) where
  carrier := {t |
    (∀ i, AnalyticOnNhd ℂ (t i) (complexFibreLineFrameChart C σ hSmooth L i).target) ∧
    (∀ i j z,
      z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)).source →
      t i z = (complexFibreLineFrameCoefficient C σ hSmooth L i j z)⁻¹ *
        t j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) *
        deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) ∧
    (∀ i z, z ∉ (complexFibreLineFrameChart C σ hSmooth L i).target → t i z = 0)}
  zero_mem' := by
    refine ⟨fun _ => analyticOnNhd_const, ?_, ?_⟩
    · intro i j z hz
      simp
    · intro i z hz
      rfl
  add_mem' := by
    intro t u ht hu
    refine ⟨fun i => (ht.1 i).add (hu.1 i), ?_, ?_⟩
    · intro i j z hz
      change t i z + u i z = _
      rw [ht.2.1 i j z hz, hu.2.1 i j z hz]
      change _ = (complexFibreLineFrameCoefficient C σ hSmooth L i j z)⁻¹ *
        (t j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) +
          u j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
            (complexFibreLineFrameChart C σ hSmooth L j)) z)) *
        deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z
      ring
    · intro i z hz
      change t i z + u i z = 0
      rw [ht.2.2 i z hz, hu.2.2 i z hz, add_zero]
  smul_mem' := by
    intro a t ht
    refine ⟨?_, ?_, ?_⟩
    · intro i
      change AnalyticOnNhd ℂ (fun z => a * t i z) _
      exact analyticOnNhd_const.mul (ht.1 i)
    · intro i j z hz
      change a * t i z = _
      rw [ht.2.1 i j z hz]
      change _ = (complexFibreLineFrameCoefficient C σ hSmooth L i j z)⁻¹ *
        (a * t j (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z)) *
        deriv ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z
      ring
    · intro i z hz
      change a * t i z = 0
      rw [ht.2.2 i z hz, mul_zero]

/-- The analytic complementary section carrier on the actual complex fibre. -/
abbrev ComplexFibreComplementaryHolomorphicSections :=
  ↥(complexFibreComplementaryHolomorphicSectionSubmodule C σ hSmooth L)

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- Positive partition charts suffice to prove holomorphy on every original
chart target, by the actual complementary transition identity. -/
theorem complexFibreIntegratedHarmonicOne_metricConjugate_analyticOnNhd
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    AnalyticOnNhd ℂ
      (complexFibreMetricConjugateFormCoefficient C σ hSmooth L H
        (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H g) i)
      (complexFibreLineFrameChart C σ hSmooth L i).target := by
  intro z hz
  let φ := complexFibreLineFrameChart C σ hSmooth L
  let p := (φ i).symm z
  let form := complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H g
  obtain ⟨j, hj⟩ := complexFibrePartition_exists_pos C σ hSmooth L P p
  have hpj : p ∈ (φ j.val).source :=
    complexFibrePartitionPositiveOpen_subset C σ hSmooth L P j hj
  let T := (φ i).symm.trans (φ j.val)
  have hij : z ∈ T.source := ⟨hz, hpj⟩
  have hjz : T z ∈ complexFibrePartitionPositiveTarget C σ hSmooth L P j := by
    refine ⟨(φ j.val).map_source hpj, ?_⟩
    change 0 < P.weight j ((φ j.val).symm ((φ j.val) p))
    have hinv : (φ j.val).symm ((φ j.val) p) = p := (φ j.val).left_inv hpj
    rw [hinv]
    exact hj
  have hcoef := (complexFibreLineFrameCoefficient_analyticOnNhd C σ hSmooth L i j.val) z hij
  have hT := (complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i j.val) z hij
  have hd := (complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth L i j.val).deriv z hij
  have hjAn := complexFibreIntegratedHarmonicOne_smoothRepresentative_metricConjugate_analyticOnNhd
    C σ hSmooth L P A H g j (T z) hjz
  have hright := ((hcoef.inv
    (complexFibreLineFrameCoefficient_ne_zero C σ hSmooth L i j.val z hij)).mul
      (hjAn.comp' hT)).mul hd
  apply hright.congr
  filter_upwards [T.open_source.mem_nhds hij] with w hw
  exact (complexFibreMetricConjugateFormCoefficient_transition
    C σ hSmooth L H form i j.val hw).symm

/-- The genuine harmonic-to-complementary-section map. Conjugate linearity is
inherited from the actual smooth reconstruction and metric conjugation. -/
def complexFibreIntegratedHarmonicOneToComplementaryHolomorphic :
    ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H →ₗ⋆[ℂ]
      ComplexFibreComplementaryHolomorphicSections C σ hSmooth L := by
  let f := (complexFibreMetricConjugateFormCoefficientMap C σ hSmooth L H).comp
    (complexFibreIntegratedHarmonicOne_smoothRepresentativeLinear C σ hSmooth L P A H)
  refine f.codRestrict (complexFibreComplementaryHolomorphicSectionSubmodule C σ hSmooth L) ?_
  intro g
  change
    (∀ i, AnalyticOnNhd ℂ
      (complexFibreMetricConjugateFormCoefficient C σ hSmooth L H
        (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H g) i)
      (complexFibreLineFrameChart C σ hSmooth L i).target) ∧ _
  refine ⟨complexFibreIntegratedHarmonicOne_metricConjugate_analyticOnNhd C σ hSmooth L P A H g,
    ?_, ?_⟩
  · intro i j z hz
    exact complexFibreMetricConjugateFormCoefficient_transition
      C σ hSmooth L H _ i j hz
  · intro i z hz
    classical
    change complexFibreMetricConjugateFormCoefficient C σ hSmooth L H
      (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H g) i z = 0
    simp only [complexFibreMetricConjugateFormCoefficient,
      complexFibreOriginalFormCoefficient, dif_neg hz, map_zero, mul_zero]

/-- On every original coefficient, the map is literally H times the
conjugate of the constructed smooth harmonic form. -/
theorem complexFibreIntegratedHarmonicOneToComplementaryHolomorphic_apply
    (g : ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    (complexFibreIntegratedHarmonicOneToComplementaryHolomorphic C σ hSmooth L P A H g).val i z =
      (H.weight i z : ℂ) * conj (complexFibreOriginalFormCoefficient C σ hSmooth L
        (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H g) i z) := rfl

end ArithCoh.Archimedean

