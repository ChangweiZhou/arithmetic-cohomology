import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalSmoothFamily
import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalDoubleProper
import RequestProject.Archimedean.SectionCartierEquationInChart

/-!
# ORIGINAL universal ordered tautological sections admit regular Cartier equations

The original arithmetic curve's GENERIC dimension-one smoothness,
already transported to its actual complex fibre by
\`complexFibreMap_smoothOfRelativeDimensionOne\`, yields
SmoothOfRelativeDimension 1 for the TRUE relative ordered
family π:T→B (separate source module).

For each point b of the REAL ordered parameter B and EACH
affine neighborhood V of either actual tautological section point
s1(b) or s2(b) in T, the existing genuine relative-smooth
section Cartier theorem
\`section_cartier_equation_in_affine_chart\` produces a
principal affine refinement inside V and a NON-ZERO-DIVISOR t
whose principal ideal is literally that section's kernel ideal.

We instantiate that geometric theorem for BOTH original
tautological sections, with the section identities and
properness/separatedness derived from ORIGINAL scheme morphisms.
No local polynomial or regular parameter is artificially chosen.

This closes the previously missing EXISTENCE of original
universal-section regular Cartier coordinates as uncompiled
source.  Remaining: sheaf-level invertibility/gluing of the
normal/conormal line; quotient I1/(I1 I2) comparison; pushforward
of the two-step extension from the true finite D to B and proof
that d_*O_D is locally free of rank two, including the diagonal.

Source only: no Lean compilation; existing branch only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The ACTUAL first universal tautological section admits a
regular local Cartier generator INSIDE ANY prescribed original
affine chart containing the selected section point.  The
generator and its regularity are conclusions, not parameters. -/
theorem complexFibreOriginalOrderedFirstSection_cartierEquation
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (b : complexFibreOriginalOrderedPairBase C σ)
    (V : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (hb : complexFibreOriginalOrderedDoubleSectionFirst C σ b ∈ V.1) :
    ∃ a : Γ(complexFibreOriginalOrderedDoubleTotal C σ, V.1),
      complexFibreOriginalOrderedDoubleSectionFirst C σ b ∈
        (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a ∧
      ∃ t : Γ(complexFibreOriginalOrderedDoubleTotal C σ,
          (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a),
        t ∈ nonZeroDivisors
          Γ(complexFibreOriginalOrderedDoubleTotal C σ,
            (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a) ∧
        (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.ideal
          ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a) =
          Ideal.span {t} := by
  let π := complexFibreOriginalOrderedDoubleProjection C σ
  let s := complexFibreOriginalOrderedDoubleSectionFirst C σ
  letI : IsProper π :=
    complexFibreOriginalOrderedDoubleProjection_isProper C σ
  letI : IsSeparated π := inferInstance
  letI : SmoothOfRelativeDimension 1 π :=
    complexFibreOriginalOrderedDoubleProjection_smoothOne C σ hSmooth
  have hs : s ≫ π =
      𝟙 (complexFibreOriginalOrderedPairBase C σ) :=
    complexFibreOriginalOrderedDoubleSectionFirst_isSection C σ
  exact section_cartier_equation_in_affine_chart
    π s hs b V hb

/-- The ACTUAL second universal tautological section likewise
admits regular Cartier generators on refinements of EVERY
prescribed original affine neighborhood, also at collision. -/
theorem complexFibreOriginalOrderedSecondSection_cartierEquation
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
    (b : complexFibreOriginalOrderedPairBase C σ)
    (V : (complexFibreOriginalOrderedDoubleTotal C σ).affineOpens)
    (hb : complexFibreOriginalOrderedDoubleSectionSecond C σ b ∈ V.1) :
    ∃ a : Γ(complexFibreOriginalOrderedDoubleTotal C σ, V.1),
      complexFibreOriginalOrderedDoubleSectionSecond C σ b ∈
        (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a ∧
      ∃ t : Γ(complexFibreOriginalOrderedDoubleTotal C σ,
          (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a),
        t ∈ nonZeroDivisors
          Γ(complexFibreOriginalOrderedDoubleTotal C σ,
            (complexFibreOriginalOrderedDoubleTotal C σ).basicOpen a) ∧
        (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.ideal
          ((complexFibreOriginalOrderedDoubleTotal C σ).affineBasicOpen a) =
          Ideal.span {t} := by
  let π := complexFibreOriginalOrderedDoubleProjection C σ
  let s := complexFibreOriginalOrderedDoubleSectionSecond C σ
  letI : IsProper π :=
    complexFibreOriginalOrderedDoubleProjection_isProper C σ
  letI : IsSeparated π := inferInstance
  letI : SmoothOfRelativeDimension 1 π :=
    complexFibreOriginalOrderedDoubleProjection_smoothOne C σ hSmooth
  have hs : s ≫ π =
      𝟙 (complexFibreOriginalOrderedPairBase C σ) :=
    complexFibreOriginalOrderedDoubleSectionSecond_isSection C σ
  exact section_cartier_equation_in_affine_chart
    π s hs b V hb

end ArithCoh.Archimedean
