module

public import RequestProject.Faltings.Calculus.OriginalHorizontalVerticalLocalCore
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-! The actual horizontal meeting is the base change of the original
horizontal immersion to the full vertical fibre. Both original projection
maps are retained. No reducedness or flatness of the residue field is used.
This supplies the geometric square for a later native ideal comparison;
it does not yet identify the ideal module or prove it locally rank one. -/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.DRR.Divisor

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- The original meeting scheme, with its literal maps to the horizontal
divisor and the full fibre, is their scheme-theoretic pullback over X. -/
theorem originalHorizontalVerticalMeeting_isPullback
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    IsPullback ((originalHorizontalCartierToBase C E).fiberι v)
      (originalHorizontalVerticalMeetingToVerticalFibre C E v)
      E.ι (C.f.fiberι v) := by
  let j := (Spec (CommRingCat.of (𝓞 K))).fromSpecResidueField v
  let a := originalHorizontalVerticalMeetingToVerticalFibre C E v
  have ha₁ : a ≫ pullback.fst C.f j =
      (originalHorizontalCartierToBase C E).fiberι v ≫ E.ι := by
    dsimp [a, originalHorizontalVerticalMeetingToVerticalFibre,
      originalHorizontalVerticalMeetingImmersion, Scheme.Hom.fiberι, j]
    rw [pullback.lift_fst]
  have ha₂ : a ≫ pullback.snd C.f j =
      pullback.snd (E.ι ≫ C.f) j := by
    dsimp [a, originalHorizontalVerticalMeetingToVerticalFibre,
      originalHorizontalCartierToBase, j]
    rw [pullback.lift_snd]
  have outer : IsPullback ((originalHorizontalCartierToBase C E).fiberι v)
      (a ≫ pullback.snd C.f j) (E.ι ≫ C.f) j := by
    rw [ha₂]
    exact IsPullback.of_hasPullback (E.ι ≫ C.f) j
  exact outer.of_bot ha₁.symm (IsPullback.of_hasPullback C.f j)

/-- Canonical comparison of the actual meeting with the categorical base
change of the original horizontal closed immersion to the full fibre. -/
noncomputable def originalHorizontalVerticalMeeting_pullbackIso
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    originalHorizontalVerticalMeetingScheme C E v ≅
      pullback E.ι (C.f.fiberι v) :=
  (originalHorizontalVerticalMeeting_isPullback C E v).isoPullback

@[simp] theorem originalHorizontalVerticalMeeting_pullbackIso_hom_fst
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    (originalHorizontalVerticalMeeting_pullbackIso C E v).hom ≫
      pullback.fst E.ι (C.f.fiberι v) =
        (originalHorizontalCartierToBase C E).fiberι v :=
  (originalHorizontalVerticalMeeting_isPullback C E v).isoPullback_hom_fst

@[simp] theorem originalHorizontalVerticalMeeting_pullbackIso_hom_snd
    (C : ProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
    (v : Spec (CommRingCat.of (𝓞 K))) :
    (originalHorizontalVerticalMeeting_pullbackIso C E v).hom ≫
      pullback.snd E.ι (C.f.fiberι v) =
        originalHorizontalVerticalMeetingToVerticalFibre C E v :=
  (originalHorizontalVerticalMeeting_isPullback C E v).isoPullback_hom_snd

end ArithCoh.Faltings.Calculus
