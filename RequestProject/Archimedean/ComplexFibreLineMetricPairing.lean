module

public import RequestProject.Archimedean.ComplexFibreSmoothLineMetric

/-!
# Hermitian pairings in the actual coefficient frames

The constructed positive weights give conjugate-linear/linear Hermitian
pairings. Their transport uses the original evaluated line coefficients. These
are compatible chart pairings; no unconstructed intrinsic fibre is renamed ℂ.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineMetricPairingPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The Hermitian chart pairing of two actual line coefficients. -/
def complexFibreLineMetricPairing
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z a b : ℂ) : ℂ :=
  (H.weight i z : ℂ) * conj a * b

/-- Conjugate symmetry of the chart pairing. -/
theorem complexFibreLineMetricPairing_conj_symm
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z a b : ℂ) :
    conj (complexFibreLineMetricPairing C σ hSmooth L H i z a b) =
      complexFibreLineMetricPairing C σ hSmooth L H i z b a := by
  simp only [complexFibreLineMetricPairing, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- Additivity in the second coefficient. -/
theorem complexFibreLineMetricPairing_add_right
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z a b c : ℂ) :
    complexFibreLineMetricPairing C σ hSmooth L H i z a (b + c) =
      complexFibreLineMetricPairing C σ hSmooth L H i z a b +
        complexFibreLineMetricPairing C σ hSmooth L H i z a c := by
  exact mul_add _ _ _

/-- Complex linearity in the second coefficient. -/
theorem complexFibreLineMetricPairing_smul_right
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z a b c : ℂ) :
    complexFibreLineMetricPairing C σ hSmooth L H i z a (c * b) =
      c * complexFibreLineMetricPairing C σ hSmooth L H i z a b := by
  unfold complexFibreLineMetricPairing
  ring

/-- Conjugate linearity in the first coefficient. -/
theorem complexFibreLineMetricPairing_smul_left
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z a b c : ℂ) :
    complexFibreLineMetricPairing C σ hSmooth L H i z (c * a) b =
      conj c * complexFibreLineMetricPairing C σ hSmooth L H i z a b := by
  simp only [complexFibreLineMetricPairing, map_mul]
  ring

/-- The diagonal is the real positive squared length already constructed. -/
theorem complexFibreLineMetricPairing_self
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z a : ℂ) :
    complexFibreLineMetricPairing C σ hSmooth L H i z a a =
      ((H.weight i z * Complex.normSq a : ℝ) : ℂ) := by
  rw [complexFibreLineMetricPairing, Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self, mul_assoc]

/-- Positive definiteness on every actual chart target. -/
theorem complexFibreLineMetricPairing_pos
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target)
    (a : ℂ) (ha : a ≠ 0) :
    0 < (complexFibreLineMetricPairing C σ hSmooth L H i z a a).re := by
  rw [complexFibreLineMetricPairing_self, Complex.ofReal_re]
  exact complexFibreLineMetric_normSq_pos C σ hSmooth L H i z hz a ha

/-- Both coefficients transform by the original g_ij; their Hermitian pairing
is exactly unchanged under the actual chart transition. -/
theorem complexFibreLineMetricPairing_transition
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) (a b : ℂ) :
    complexFibreLineMetricPairing C σ hSmooth L H i z
      (complexFibreLineFrameCoefficient C σ hSmooth L i j z * a)
      (complexFibreLineFrameCoefficient C σ hSmooth L i j z * b) =
    complexFibreLineMetricPairing C σ hSmooth L H j
      (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z) a b := by
  let g := complexFibreLineFrameCoefficient C σ hSmooth L i j z
  let w := ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
    (complexFibreLineFrameChart C σ hSmooth L j)) z
  have hn := complexFibreLineMetric_normSq_invariant C σ hSmooth L H i j z hz (1 : ℂ)
  simp only [mul_one, Complex.normSq_one] at hn
  have hc : (H.weight i z : ℂ) * (Complex.normSq g : ℂ) = (H.weight j w : ℂ) := by
    exact_mod_cast hn
  change (H.weight i z : ℂ) * conj (g * a) * (g * b) =
    (H.weight j w : ℂ) * conj a * b
  rw [map_mul]
  calc
    _ = ((H.weight i z : ℂ) * (conj g * g)) * conj a * b := by ring
    _ = _ := by rw [← Complex.normSq_eq_conj_mul_self, hc]

/-- In particular, the pairing of genuine global smooth descent sections is
independent of the actual coefficient chart used to evaluate it. -/
theorem complexFibreLineMetricPairing_section_invariant
    (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
    (f g : complexFibreSmoothLineZeroSubmodule C σ hSmooth L)
    (i j : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
      (complexFibreLineFrameChart C σ hSmooth L j)).source) :
    complexFibreLineMetricPairing C σ hSmooth L H i z (f.val i ⟨z, hz.1⟩) (g.val i ⟨z, hz.1⟩) =
    complexFibreLineMetricPairing C σ hSmooth L H j
      (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z)
      (f.val j ⟨_, (complexFibreLineFrameChart C σ hSmooth L j).map_source hz.2⟩)
      (g.val j ⟨_, (complexFibreLineFrameChart C σ hSmooth L j).map_source hz.2⟩) := by
  rw [f.property.2 i j z hz, g.property.2 i j z hz]
  exact complexFibreLineMetricPairing_transition C σ hSmooth L H i j z hz _ _

end ArithCoh.Archimedean
