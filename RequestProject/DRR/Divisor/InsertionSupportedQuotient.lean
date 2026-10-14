module

public import RequestProject.DRR.Divisor.ClosedUnitEpi
public import RequestProject.DRR.Divisor.InsertionKernel

/-!
# The original insertion cokernel is the supported restriction quotient

For the genuine closed immersion and original locally rank-one module, the
actual pullback/pushforward unit is an epimorphism. Its actual kernel inclusion
therefore has the original supported restriction sheaf as its cokernel. The
comparison retains the literal quotient projection, rather than assuming a
sheaf isomorphism or a map-level compatibility.
-/

@[expose] public section
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ArithCoh.DRR.Divisor

variable {X D : Scheme.{u}} (ι : D ⟶ X) [IsClosedImmersion ι] (N : X.Modules)
  (hN : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧
    Nonempty (N.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf))

include hN in
/-- The original supported restriction map is a colimiting cokernel cofork
of the original insertion kernel inclusion. -/
def insertionSupportedQuotientIsColimit :
    IsColimit (CokernelCofork.ofπ (insertionSequence ι N).g
      (insertionSequence ι N).zero) := by
  haveI : Epi (insertionSequence ι N).g := closedImmersion_unit_epi ι N hN
  exact Abelian.epiIsCokernelOfKernel _ (limit.isLimit _)

/-- Canonical comparison from the actual insertion cokernel to the literal
supported pullback/pushforward sheaf. -/
def insertionSupportedQuotientIso :
    cokernel (insertionSequence ι N).f ≅ restrictQuot ι N :=
  (cokernelIsCokernel (insertionSequence ι N).f).coconePointUniqueUpToIso
    (insertionSupportedQuotientIsColimit ι N hN)

/-- The canonical comparison sends the cokernel projection to the original
restriction unit, with no supplied compatibility premise. -/
@[reassoc (attr := simp)]
theorem insertionSupportedQuotientIso_π :
    cokernel.π (insertionSequence ι N).f ≫ (insertionSupportedQuotientIso ι N hN).hom =
      (Scheme.Modules.pullbackPushforwardAdjunction ι).unit.app N :=
  (cokernelIsCokernel (insertionSequence ι N).f).comp_coconePointUniqueUpToIso_hom
    (insertionSupportedQuotientIsColimit ι N hN) WalkingParallelPair.one

end ArithCoh.DRR.Divisor
