import LocalTemperedNativeCoverRationalRestriction

/-!
# Transporting a covering-point action through the actual cover functor

Restriction of the actual covering-curve path produces a path on the
original base curve, and the actual rational Galois action restricts along
it. This is the functorial integration lemma for the already constructed
covering-point path; it does not assert path existence by adding a premise
to the final source construction.

Draft pending scoped verification.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Pi1.Orbifold TemperedFundamentalGroups

namespace Iut.SourceFaithful.LocalTemperedNativeCoverTransport

open LocalTemperedRationalPoint LocalTemperedPathSection
open LocalTemperedNativeCoverRationalRestriction
universe u
variable {K Ωp Ωg : Type u} [Field K] [Field Ωp] [Field Ωg]
  [Algebra K Ωp] [Algebra K Ωg]
  (O : ValuationSubring K) [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O] [Algebra.IsAlgebraic K Ωp]
  {R : Type u} [CommRing R] [Algebra K R] [Algebra R K]
  {R' : Type u} [CommRing R'] [Algebra K R'] [Algebra R' K]
  [Algebra R R'] [IsScalarTower K R R'] [IsScalarTower R R' K]
  [Algebra R Ωp] [Algebra R' Ωp] [IsScalarTower R R' Ωp]
  [IsScalarTower K R Ωp] [IsScalarTower K R' Ωp]
  [IsScalarTower R K Ωp] [IsScalarTower R' K Ωp]
  [Algebra R Ωg] [Algebra R' Ωg] [IsScalarTower R R' Ωg]
  [IsScalarTower K R Ωg] [IsScalarTower K R' Ωg]
  {A : Type u} [Group A] [MulSemiringAction A R] [SMulCommClass A K R]
  {A' : Type u} [Group A'] [MulSemiringAction A' R'] [SMulCommClass A' K R']
  (mu : OrbMap R A R' A')
  (Vp : ValuationSubring Ωp) (hp : Vp.comap (algebraMap K Ωp) = O)
  (Vg : ValuationSubring Ωg) (hg : Vg.comap (algebraMap K Ωg) = O)
  (eta : tempFibre O R' A' Vp hp ≅ tempFibre O R' A' Vg hg)

/-- The restricted whole-cover path retains both original endpoint fields
and both original extending valuations. -/
def restrictedPath : tempFibre O R A Vp hp ≅ tempFibre O R A Vg hg :=
  (TempObj.bcFibreIso mu Vp hp).symm ≪≫
    Functor.isoWhiskerLeft (TempObj.bcFunctor mu) eta ≪≫ TempObj.bcFibreIso mu Vg hg

/-- The induced map of generic tempered groups sends the source action to
the base rational action transported along the restricted path. -/
theorem transport_rationalAction (sigma : Ωp ≃ₐ[K] Ωp) :
    temperedPi1Map mu Vg hg (transport eta (rationalAction O R' A' Vp hp sigma)) =
      transport (restrictedPath O mu Vp hp Vg hg eta)
        (rationalAction O R A Vp hp sigma) := by
  change FibreAut.restrict (TempObj.bcFunctor mu) (TempObj.bcFibreIso mu Vg hg)
      (transport eta (rationalAction O R' A' Vp hp sigma)) = _
  rw [restrict_transport (TempObj.bcFunctor mu) (TempObj.bcFibreIso mu Vp hp),
    rationalAction_restrict O mu Vp hp sigma]
  rfl

end Iut.SourceFaithful.LocalTemperedNativeCoverTransport

#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverTransport.restrictedPath
#print axioms Iut.SourceFaithful.LocalTemperedNativeCoverTransport.transport_rationalAction
