module

public import RequestProject.Archimedean.ComplexFibreComplementaryToHarmonic
public import RequestProject.Archimedean.ComplexFibreIntegratedH1Metric

/-!
# Actual analytic Serre anti-linear equivalences

The positive original metric makes coefficient conjugation injective.
Injectivity of original smooth reconstruction then makes the constructed
harmonic-to-complementary map injective; its genuine Stokes converse already
proves surjectivity. The resulting anti-linear equivalence is transported
along the established actual Dolbeault/sheaf H1 harmonic isometries.

The complementary carrier remains the actual frame/Jacobian coefficient
space. No algebraic canonical-line or GAGA identification is asserted.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance analyticSerreEquivalencePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- Positive metric conjugation separates original smooth forms on the
actual atlas; evaluation at one determines each anti-complex-linear form. -/
theorem complexFibreMetricConjugateFormCoefficientMap_injective :
    Function.Injective (complexFibreMetricConjugateFormCoefficientMap C σ hSmooth L H) := by
  intro f g h
  apply Subtype.ext
  funext i z
  ext v
  have hc := congrFun (congrFun h i) z.val
  change (H.weight i z.val : ℂ) * conj
      (complexFibreOriginalFormCoefficient C σ hSmooth L f i z.val) =
    (H.weight i z.val : ℂ) * conj
      (complexFibreOriginalFormCoefficient C σ hSmooth L g i z.val) at hc
  have hH : (H.weight i z.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (H.positive i z.val z.property.1))
  have he := congrArg conj (mul_left_cancel₀ hH hc)
  simp only [Complex.conj_conj, complexFibreOriginalFormCoefficient,
    dif_pos z.property.1] at he
  have hf : f.val i z v = star v * f.val i z 1 := by
    simpa only [mul_one] using f.property.2.1 i z v 1
  have hg : g.val i z v = star v * g.val i z 1 := by
    simpa only [mul_one] using g.property.2.1 i z v 1
  rw [hf, hg, he]

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)

local notation "Harm" => ComplexFibreIntegratedHarmonicOne C σ hSmooth L P A H
local notation "Comp" => ComplexFibreComplementaryHolomorphicSections C σ hSmooth L

/-- The actual harmonic metric-conjugation map is injective, using the
proved exact smooth representative and the injective adjoint-graph input. -/
theorem complexFibreIntegratedHarmonicOneToComplementaryHolomorphic_injective :
    Function.Injective
      (complexFibreIntegratedHarmonicOneToComplementaryHolomorphic C σ hSmooth L P A H) := by
  intro g h hgh
  have hcoef : complexFibreMetricConjugateFormCoefficientMap C σ hSmooth L H
      (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H g) =
    complexFibreMetricConjugateFormCoefficientMap C σ hSmooth L H
      (complexFibreIntegratedHarmonicOne_smoothRepresentative C σ hSmooth L P A H h) :=
    congrArg Subtype.val hgh
  have hs := complexFibreMetricConjugateFormCoefficientMap_injective C σ hSmooth L H hcoef
  apply Subtype.ext
  apply complexFibreIntegratedAdjointGraphInput_injective C σ hSmooth L P A H
  rw [← complexFibreIntegratedHarmonicOne_smoothRepresentative_toL2 C σ hSmooth L P A H g,
    ← complexFibreIntegratedHarmonicOne_smoothRepresentative_toL2 C σ hSmooth L P A H h, hs]

/-- The genuine harmonic/holomorphic anti-linear equivalence. -/
def complexFibreIntegratedHarmonicOneEquivComplementaryHolomorphic : Harm ≃ₗ⋆[ℂ] Comp :=
  LinearEquiv.ofBijective
    (complexFibreIntegratedHarmonicOneToComplementaryHolomorphic C σ hSmooth L P A H)
    ⟨complexFibreIntegratedHarmonicOneToComplementaryHolomorphic_injective C σ hSmooth L H P A,
      complexFibreIntegratedHarmonicOneToComplementaryHolomorphic_surjective C σ hSmooth L P A H⟩

theorem complexFibreIntegratedHarmonicOneEquivComplementaryHolomorphic_apply (g : Harm) :
    complexFibreIntegratedHarmonicOneEquivComplementaryHolomorphic C σ hSmooth L H P A g =
      complexFibreIntegratedHarmonicOneToComplementaryHolomorphic C σ hSmooth L P A H g := rfl

/-- Its inverse is the explicit inverse-metric and Stokes construction. -/
theorem complexFibreIntegratedHarmonicOneEquivComplementaryHolomorphic_symm_apply (t : Comp) :
    (complexFibreIntegratedHarmonicOneEquivComplementaryHolomorphic C σ hSmooth L H P A).symm t =
      complexFibreComplementaryHolomorphicToHarmonicOne C σ hSmooth L P A H t := by
  apply (complexFibreIntegratedHarmonicOneEquivComplementaryHolomorphic C σ hSmooth L H P A).injective
  rw [LinearEquiv.apply_symm_apply,
    complexFibreIntegratedHarmonicOneEquivComplementaryHolomorphic_apply,
    complexFibreIntegratedHarmonicOneToComplementaryHolomorphic_rightInverse]

/-- Original Dolbeault H1, through its proved harmonic isometry, is
anti-linearly equivalent to actual complementary holomorphic sections. -/
def complexFibreIntegratedH1EquivComplementaryHolomorphic :
    ComplexFibreIntegratedH1 C σ hSmooth L P A H ≃ₗ⋆[ℂ] Comp :=
  (complexFibreIntegratedH1IsometryHarmonic C σ hSmooth L P A H).toLinearEquiv.trans
    (complexFibreIntegratedHarmonicOneEquivComplementaryHolomorphic C σ hSmooth L H P A)

/-- The same actual equivalence on intrinsic holomorphic-sheaf H1. -/
def complexFibreIntegratedSheafH1EquivComplementaryHolomorphic (hL : LocallyRankOne L) :
    ComplexFibreIntegratedSheafH1 C σ hSmooth L P A H hL ≃ₗ⋆[ℂ] Comp :=
  (complexFibreIntegratedSheafH1IsometryHarmonic C σ hSmooth L P A H hL).toLinearEquiv.trans
    (complexFibreIntegratedHarmonicOneEquivComplementaryHolomorphic C σ hSmooth L H P A)

end ArithCoh.Archimedean
