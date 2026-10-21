import ActualThetaKummerSourceTypes

/-!
# The ORIGINAL underlined native presentation is a scheme

The actual underlined X has pm=false by its supplied IsTypeOneEllTors
condition. In its unchanged genuine affine presentation H=HL, so its actual
atlas quotient A=H/HL is subsingleton. The translation subgroup M is
already retained in the coordinate ring's invariant field. No ring,
category, basepoint or original PiX is replaced by a different presentation.
-/
noncomputable section
namespace Iut.SourceFaithful.LocalSourceBindingNativeScheme

open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes

universe u

private theorem quotientSelf_subsingleton {G : Type u} [Group G] (H : Subgroup G) :
    Subsingleton (H ⧸ H.subgroupOf H) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with | h a =>
    induction b using Quotient.inductionOn with | h b =>
      apply QuotientGroup.eq.mpr
      exact (a⁻¹*b).property

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D)

theorem original_pm_false : (localCurve h27 D w).pm = false := by
  change D.orb.XKu.pm = false
  exact D.orb.XKu_type.2.2.1

/-- The exact existing native A is trivial, without changing any original
objects or demanding a new atlas-triviality assumption. -/
theorem nativeActing_subsingleton : Subsingleton (nativeAffine h27 D w).A := by
  letI : CharZero (Iut.localCompletion (D.V.sectFin w)) :=
    charZero_of_injective_algebraMap (algebraMap D.Kt _).injective
  unfold nativeAffine
  rw [Orbicurve.temperedPresentation_of_charZero]
  change Subsingleton (Genuine.galoisData (localCurve h27 D w).E
    (localCurve h27 D w).level (localCurve h27 D w).M (localCurve h27 D w).pm).A
  rw [original_pm_false h27 D w]
  change Subsingleton (((Genuine.galoisData (localCurve h27 D w).E
    (localCurve h27 D w).level (localCurve h27 D w).M false).H) ⧸
      (Genuine.galoisData (localCurve h27 D w).E
        (localCurve h27 D w).level (localCurve h27 D w).M false).H.subgroupOf
      (Genuine.galoisData (localCurve h27 D w).E
        (localCurve h27 D w).level (localCurve h27 D w).M false).H)
  exact quotientSelf_subsingleton _

end Iut.SourceFaithful.LocalSourceBindingNativeScheme

#print axioms Iut.SourceFaithful.LocalSourceBindingNativeScheme.original_pm_false
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeScheme.nativeActing_subsingleton
