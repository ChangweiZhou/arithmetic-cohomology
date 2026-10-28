module

public import RequestProject.Jorgenson.Surface.AtlasPort.SmoothLineMetric

/-!
# Hermitian pairings in the actual coefficient frames

The constructed positive weights give conjugate-linear/linear Hermitian
pairings. Their transport uses the original evaluated line coefficients. These
are compatible chart pairings; no unconstructed intrinsic fibre is renamed ℂ.
-/

@[expose] public noncomputable section

open CategoryTheory

open scoped ContDiff Topology ComplexConjugate

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


/-- The Hermitian chart pairing of two actual line coefficients. -/
def complexFibreLineMetricPairing
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (i : 𝔛.ι) (z a b : ℂ) : ℂ :=
  (H.weight i z : ℂ) * conj a * b

/-- Conjugate symmetry of the chart pairing. -/
theorem complexFibreLineMetricPairing_conj_symm
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (i : 𝔛.ι) (z a b : ℂ) :
    conj (complexFibreLineMetricPairing 𝔛 H i z a b) =
      complexFibreLineMetricPairing 𝔛 H i z b a := by
  simp only [complexFibreLineMetricPairing, map_mul, Complex.conj_ofReal, Complex.conj_conj]
  ring

/-- Additivity in the second coefficient. -/
theorem complexFibreLineMetricPairing_add_right
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (i : 𝔛.ι) (z a b c : ℂ) :
    complexFibreLineMetricPairing 𝔛 H i z a (b + c) =
      complexFibreLineMetricPairing 𝔛 H i z a b +
        complexFibreLineMetricPairing 𝔛 H i z a c := by
  exact mul_add _ _ _

/-- Complex linearity in the second coefficient. -/
theorem complexFibreLineMetricPairing_smul_right
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (i : 𝔛.ι) (z a b c : ℂ) :
    complexFibreLineMetricPairing 𝔛 H i z a (c * b) =
      c * complexFibreLineMetricPairing 𝔛 H i z a b := by
  unfold complexFibreLineMetricPairing
  ring

/-- Conjugate linearity in the first coefficient. -/
theorem complexFibreLineMetricPairing_smul_left
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (i : 𝔛.ι) (z a b c : ℂ) :
    complexFibreLineMetricPairing 𝔛 H i z (c * a) b =
      conj c * complexFibreLineMetricPairing 𝔛 H i z a b := by
  simp only [complexFibreLineMetricPairing, map_mul]
  ring

/-- The diagonal is the real positive squared length already constructed. -/
theorem complexFibreLineMetricPairing_self
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (i : 𝔛.ι) (z a : ℂ) :
    complexFibreLineMetricPairing 𝔛 H i z a a =
      ((H.weight i z * Complex.normSq a : ℝ) : ℂ) := by
  rw [complexFibreLineMetricPairing, Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self, mul_assoc]

/-- Positive definiteness on every actual chart target. -/
theorem complexFibreLineMetricPairing_pos
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (i : 𝔛.ι) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target)
    (a : ℂ) (ha : a ≠ 0) :
    0 < (complexFibreLineMetricPairing 𝔛 H i z a a).re := by
  rw [complexFibreLineMetricPairing_self, Complex.ofReal_re]
  exact complexFibreLineMetric_normSq_pos 𝔛 H i z hz a ha

/-- Both coefficients transform by the original g_ij; their Hermitian pairing
is exactly unchanged under the actual chart transition. -/
theorem complexFibreLineMetricPairing_transition
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (i j : 𝔛.ι) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) (a b : ℂ) :
    complexFibreLineMetricPairing 𝔛 H i z
      (complexFibreLineFrameCoefficient 𝔛 i j z * a)
      (complexFibreLineFrameCoefficient 𝔛 i j z * b) =
    complexFibreLineMetricPairing 𝔛 H j
      (((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) a b := by
  let g := complexFibreLineFrameCoefficient 𝔛 i j z
  let w := ((complexFibreLineFrameChart 𝔛 i).symm.trans
    (complexFibreLineFrameChart 𝔛 j)) z
  have hn := complexFibreLineMetric_normSq_invariant 𝔛 H i j z hz (1 : ℂ)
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
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
    (f g : complexFibreSmoothLineZeroSubmodule 𝔛)
    (i j : 𝔛.ι) (z : ℂ)
    (hz : z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
      (complexFibreLineFrameChart 𝔛 j)).source) :
    complexFibreLineMetricPairing 𝔛 H i z (f.val i ⟨z, hz.1⟩) (g.val i ⟨z, hz.1⟩) =
    complexFibreLineMetricPairing 𝔛 H j
      (((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z)
      (f.val j ⟨_, (complexFibreLineFrameChart 𝔛 j).map_source hz.2⟩)
      (g.val j ⟨_, (complexFibreLineFrameChart 𝔛 j).map_source hz.2⟩) := by
  rw [f.property.2 i j z hz, g.property.2 i j z hz]
  exact complexFibreLineMetricPairing_transition 𝔛 H i j z hz _ _

end ArithCoh.Archimedean.AtlasPort