import RequestProject.Archimedean.ThetaFamily.OriginalPointDivisorOuterSection
import RequestProject.Archimedean.ThetaFamily.OriginalTensorLocalFrames
import RequestProject.Archimedean.SmoothSectionIdealFrames

/-!
# The canonical outer frame of the original complex-fibre divisor line

The original smooth curve proves invertibility of each actual point ideal.
The moving dual has genuine local frames obtained by dualizing its regular
ideal equations. The outer frame itself remains the literal moving ideal
inclusion tensored with the inverse image of one under the fixed inclusion.
The line is `O(q-p)` on `complexFibre C sigma`.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda

namespace ArithCoh.Archimedean.ThetaFamily

/-- Only the duals of actual invertible ideals are needed here. Their genuine
regular-equation frames supply the original dual sheaf's local frames. -/
theorem originalInvertibleIdealDual_locallyRankOne
    {X : Scheme.{0}} (I : X.IdealSheafData) (hI : I.IsInvertible) :
    LocallyRankOne (Scheme.Modules.dual I.toModules) := by
  intro x
  obtain ⟨U, a, hxa, t, ht, hCartier⟩ := hI x
  let W : X.affineOpens := X.affineBasicOpen a
  let s : Γ(I.toModules, W.1) := I.regularEquationSection W t hCartier
  have hs : Scheme.Modules.IsFrameOn s W.1 :=
    I.isFrameOn_regularEquationSection W ht hCartier
  exact ⟨W.1, hxa,
    ⟨sectionFrameRestrictionUnitIso (Scheme.Modules.dual I.toModules) W.1
      (Scheme.Modules.dualFrame s hs) (Scheme.Modules.isFrameOn_dualFrame s hs)⟩⟩

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

include hSmooth

/-- The original complex-valued point is a section of the actual smooth
complex-fibre curve; its kernel ideal is globally invertible. -/
theorem originalComplexPointIdeal_isInvertible (p : ComplexRationalPoint C σ) :
    p.val.ker.IsInvertible := by
  letI : IsProper (complexFibreMap C σ) := complexFibreMap_isProper C σ
  letI : SmoothOfRelativeDimension 1 (complexFibreMap C σ) :=
    complexFibreMap_smoothOfRelativeDimensionOne C σ hSmooth
  exact smoothCurveSection_idealIsInvertible (complexFibreMap C σ) p.val p.property

/-- Actual point-ideal local rank one is proved, rather than supplied. -/
theorem originalComplexPointIdeal_locallyRankOne (p : ComplexRationalPoint C σ) :
    LocallyRankOne p.val.ker.toModules :=
  invertibleIdeal_toModules_locallyRankOne p.val.ker
    (originalComplexPointIdeal_isInvertible C σ hSmooth p)

/-- Actual moving dual local rank one comes from the proved regular frames. -/
theorem originalComplexPointIdealDual_locallyRankOne (q : ComplexRationalPoint C σ) :
    LocallyRankOne (Scheme.Modules.dual q.val.ker.toModules) :=
  originalInvertibleIdealDual_locallyRankOne q.val.ker
    (originalComplexPointIdeal_isInvertible C σ hSmooth q)

/-- The canonical section is a genuine frame on the complement of the two
actual point supports. No point-ideal frame or rank hypothesis is supplied. -/
theorem originalPointDivisorOuterSection_isFrame (p q : ComplexRationalPoint C σ) :
    Scheme.Modules.IsFrameOn (originalPointDivisorOuterSection C σ p q)
      (originalPointDivisorOuterOpen C σ p q) :=
  originalTensorFrame_isFrameOn
    (originalComplexPointIdealDual_locallyRankOne C σ hSmooth q)
    (originalComplexPointIdeal_locallyRankOne C σ hSmooth p)
    (originalPointDivisorOuterMovingDual C σ p q)
    (originalPointDivisorOuterFixed C σ p q)
    (originalPointDivisorOuterMovingDual_isFrame C σ p q)
    (originalPointDivisorOuterFixed_isFrame C σ p q)

end ArithCoh.Archimedean.ThetaFamily
