import GateAGraphCharacter

/-! SOURCE ONLY. Unfold the SAME original native presentation. No substitute
Acting, action on a cover, split tower or sheet removal is constructed here. -/
noncomputable section
namespace Iut.SourceFaithful.GateAOriginalNativeActing
open NumberField Iut.LocalConstruct ActualHolomorphicPrimeStrip
open ActualThetaKummerSourceTypes GateATateModel Iut.Anabelian
universe u

private theorem selfQuotient_subsingleton {G : Type*} [Group G] (H : Subgroup G) :
    Subsingleton (H ⧸ H.subgroupOf H) := by
  rw [Subgroup.subgroupOf_self]
  exact QuotientGroup.subsingleton_quotient_top

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (w : Index h27 D)

/-- The original underlined source has pm=false, hence its ACTUAL H/HL is
H/H. This proves a property of the existing nativeA, not a replacement. -/
theorem nativeActing_subsingleton : Subsingleton ((nativeAffine h27 D w).A) := by
  rw [nativeAffine_eq h27 D w]
  change Subsingleton ((Genuine.galoisData (localCurve h27 D w).E
    (localCurve h27 D w).level (localCurve h27 D w).M false).A)
  unfold Pi1.Orbifold.GaloisData.A
  change Subsingleton
    (((Genuine.Hgp (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M false).comap (Genuine.galHom (localCurve h27 D w).E)) ⧸
    (((Genuine.Hgp (localCurve h27 D w).E (localCurve h27 D w).level
      (localCurve h27 D w).M false).comap (Genuine.galHom (localCurve h27 D w).E)).subgroupOf
      ((Genuine.Hgp (localCurve h27 D w).E (localCurve h27 D w).level
        (localCurve h27 D w).M false).comap (Genuine.galHom (localCurve h27 D w).E))))
  exact selfQuotient_subsingleton _

/-- Any HONEST original source group map to this actual nativeA is onto.
An honest source group/action still has to be built; none is postulated here. -/
theorem nativeActing_projection_surjective {H : Type*} [Group H]
    (π : H →* (nativeAffine h27 D w).A) : Function.Surjective π := by
  intro a
  refine ⟨1,?_⟩
  rw [map_one]
  exact (nativeActing_subsingleton h27 D w).elim _ _

end Iut.SourceFaithful.GateAOriginalNativeActing
#print axioms Iut.SourceFaithful.GateAOriginalNativeActing.nativeActing_subsingleton
#print axioms Iut.SourceFaithful.GateAOriginalNativeActing.nativeActing_projection_surjective
