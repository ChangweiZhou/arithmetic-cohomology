import RequestProject.Archimedean.ComplexFibreOriginalOrderedUniversalSmoothFamily
import RequestProject.Reuse.AnthropicSectionCartier
import RequestProject.Vasiu.IdealSheafModuleFrames
import RequestProject.RelativeCanonical.SectionFrameIso

/-!
# Genuine invertible Cartier ideal sheaves of the ORIGINAL ordered double divisor

The ordered parameter is the actual scheme B=X_C×X_C and the total curve
T=X_C×B, with projection π:T→B. From the ORIGINAL generic smoothness,
the earlier producer gives SmoothOfRelativeDimension 1 π.

The repository's existing section_local_equation has a stronger conclusion
than the previous local-chart applications: it produces a REGULAR local
principal generator of the genuine ideal of a section at EVERY point of T,
including points OUTSIDE the section's image. Its conclusion is literally
Scheme.IdealSheafData.IsInvertible, already defined in
RequestProject.Reuse.AnthropicRelativeDivisor.

We apply the theorem to BOTH actual tautological sections to construct

    IsInvertible (ker(s1))
    IsInvertible (ker(s2))
    IsInvertible (ker(s1) * ker(s2)).

We also prove that every IsInvertible actual ideal sheaf defines a locally
rank-one O-module via the existing regularEquationSection frame theorem,
then specialize this to all three ORIGINAL ideals.

The result gives genuine, globally invertible IDEAL MODULE SHEAVES,
not just pointwise fibre frames or principal ideals on a chosen affine.
It is the essential missing Cartier input for sheafifying
  I1/(I1 I2) ≅ s2_* s2^* I1
and proving finite flatness over B.

No claim is made that d_* O_D is already finite locally free rank two.
No Lean/Lake/CI execution; source candidate only.
-/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves

namespace ArithCoh.Archimedean

/-- The original smooth relative-dimension-one SECTION theorem proves
global invertibility of the actual *ideal sheaf* of that section.
The regular local equation exists at every point, not merely on
the section's support. -/
theorem smoothCurveSection_idealIsInvertible
    {X B : Scheme.{0}} (π : X ⟶ B)
    [IsSeparated π] [SmoothOfRelativeDimension 1 π]
    (s : B ⟶ X) (hs : s ≫ π = 𝟙 B) :
    (s.ker).IsInvertible := by
  intro x
  exact section_local_equation π s hs x

/-- Every invertible ideal in the ACTUAL original scheme's
IdealSheafData sense defines a genuinely locally rank-one
module sheaf. The basis on ALL subopens is derived from
VasiuICM's regular-equation frame proof, not assumed. -/
theorem invertibleIdeal_toModules_locallyRankOne
    {X : Scheme.{0}} (I : X.IdealSheafData)
    (hI : I.IsInvertible) :
    LocallyRankOne I.toModules := by
  intro x
  obtain ⟨U, a, hxa, t, ht, hCartier⟩ := hI x
  let W : X.affineOpens := X.affineBasicOpen a
  let s : Γ(I.toModules, W.1) :=
    I.regularEquationSection W t hCartier
  have hs : Scheme.Modules.IsFrameOn s W.1 :=
    I.isFrameOn_regularEquationSection W ht hCartier
  exact ⟨W.1, hxa,
    ⟨ArithCoh.RelativeCanonical.sectionFrameRestrictionUnitIso
      I.toModules W.1 s hs⟩⟩

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- The FIRST genuine tautological section of the ORIGINAL
ordered pair family has a globally invertible Cartier ideal. -/
theorem complexFibreOriginalOrderedFirstIdeal_isInvertible
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.IsInvertible := by
  let π := complexFibreOriginalOrderedDoubleProjection C σ
  let s := complexFibreOriginalOrderedDoubleSectionFirst C σ
  letI : IsProper π :=
    complexFibreOriginalOrderedDoubleProjection_isProper C σ
  letI : IsSeparated π := inferInstance
  letI : SmoothOfRelativeDimension 1 π :=
    complexFibreOriginalOrderedDoubleProjection_smoothOne C σ hSmooth
  exact smoothCurveSection_idealIsInvertible π s
    (complexFibreOriginalOrderedDoubleSectionFirst_isSection C σ)

/-- The SECOND genuine tautological section, with the same
full relative smoothness assumption and no disjointness condition. -/
theorem complexFibreOriginalOrderedSecondIdeal_isInvertible
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.IsInvertible := by
  let π := complexFibreOriginalOrderedDoubleProjection C σ
  let s := complexFibreOriginalOrderedDoubleSectionSecond C σ
  letI : IsProper π :=
    complexFibreOriginalOrderedDoubleProjection_isProper C σ
  letI : IsSeparated π := inferInstance
  letI : SmoothOfRelativeDimension 1 π :=
    complexFibreOriginalOrderedDoubleProjection_smoothOne C σ hSmooth
  exact smoothCurveSection_idealIsInvertible π s
    (complexFibreOriginalOrderedDoubleSectionSecond_isSection C σ)

/-- The ACTUAL global PRODUCT ideal defining the double-point
closed subscheme is itself invertible, including along the
diagonal where the fibre is nonreduced. No added local
Cartier or rank-two assumption is needed. -/
theorem complexFibreOriginalOrderedDoubleIdeal_isInvertible
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    (complexFibreOriginalOrderedDoubleIdeal C σ).IsInvertible := by
  exact (complexFibreOriginalOrderedFirstIdeal_isInvertible C σ hSmooth).mul
    (complexFibreOriginalOrderedSecondIdeal_isInvertible C σ hSmooth)

/-- The true FIRST ideal module of the actual relative original
curve is locally a free line, not just its fibre at a complex point. -/
theorem complexFibreOriginalOrderedFirstIdeal_locallyRankOne
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    LocallyRankOne
      ((complexFibreOriginalOrderedDoubleSectionFirst C σ).ker.toModules) :=
  invertibleIdeal_toModules_locallyRankOne
    (complexFibreOriginalOrderedDoubleSectionFirst C σ).ker
    (complexFibreOriginalOrderedFirstIdeal_isInvertible C σ hSmooth)

/-- The true SECOND tautological ideal likewise defines a line
sheaf, with full compatibility of actual open restrictions. -/
theorem complexFibreOriginalOrderedSecondIdeal_locallyRankOne
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    LocallyRankOne
      ((complexFibreOriginalOrderedDoubleSectionSecond C σ).ker.toModules) :=
  invertibleIdeal_toModules_locallyRankOne
    (complexFibreOriginalOrderedDoubleSectionSecond C σ).ker
    (complexFibreOriginalOrderedSecondIdeal_isInvertible C σ hSmooth)

/-- The real product ideal sheaf I_D=I1 I2 of the ORIGINAL
universal double subscheme is itself a locally rank-one
module sheaf on T, including coincident points. -/
theorem complexFibreOriginalOrderedDoubleIdeal_locallyRankOne
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) :
    LocallyRankOne ((complexFibreOriginalOrderedDoubleIdeal C σ).toModules) :=
  invertibleIdeal_toModules_locallyRankOne
    (complexFibreOriginalOrderedDoubleIdeal C σ)
    (complexFibreOriginalOrderedDoubleIdeal_isInvertible C σ hSmooth)

end ArithCoh.Archimedean
