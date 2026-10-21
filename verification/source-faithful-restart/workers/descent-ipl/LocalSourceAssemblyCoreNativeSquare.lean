import LocalSourceAssemblyNativeCoreBaseChange

/-! The actual original descended-core localization factors through the SAME
native global core. Construct that native coordinate map and prove the entire
ring/ideal square, using the already proved original base-change formula.
Neither an independent local point matching nor a commuting square is input.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.LocalSourceAssemblyCoreNativeSquare

open Iut.Anabelian NumberField Polynomial
open ActualOriginalAllLogDiagramVerticesFields ActualOriginalAllLogDiagramVerticesCore
open LocalSourceAssemblyCoricLocalization LocalSourceAssemblyNativeCoreBaseChange

variable (h27 : AffOrbicurve.CanLift27.{u}) (D : Iut.SourceFaithful.ThetaData h27)
  (S : CoreDescent h27 D) (w : FinitePlace (WholeField D))
include h27

/-- The literal original local core uses the base change of the original D.E
along the actual initial-field/selected-place completion map. -/
theorem localCore_E : (originalLocalCore D w).E =
    D.E.map (initialCompletionValue h27 D w) := by
  ext <;> rfl

/-- The native-global to native-local coordinate map. Its endpoints and
coordinates are both original `isoHemi` objects. -/
def nativeCoreMap : (nativeCore h27 D).A →+* LocalCoreRing D w :=
  (localNativeCoordinate h27 D w).symm.toRingHom.comp
    ((Polynomial.mapRingHom (initialCompletionValue h27 D w)).comp
      (nativeCoordinate D.E).toRingHom)

theorem nativeCoreMap_coordinate (a : (nativeCore h27 D).A) :
    localNativeCoordinate h27 D w (nativeCoreMap h27 D w a) =
      (nativeCoordinate D.E a).map (initialCompletionValue h27 D w) :=
  (localNativeCoordinate h27 D w).apply_symm_apply _

/-- The original S.coordinate and the actual local base change form the same
square on EVERY global coordinate, not only the marked variable. -/
theorem nativeCoreMap_square (a : S.core.A) :
    nativeCoreMap h27 D w (coordinate h27 D S a) =
      globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w) a := by
  apply (localNativeCoordinate h27 D w).injective
  rw [nativeCoreMap_coordinate, coreCoordinateBaseChange_original]
  rfl

/-- Consequently the full actual ideal contraction square is FORCED. -/
theorem nativeCoreMap_contraction (q : Ideal (LocalCoreRing D w)) :
    (q.comap (nativeCoreMap h27 D w)).comap (coordinate h27 D S).toRingHom =
      q.comap (globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w)) := by
  ext a
  change nativeCoreMap h27 D w (coordinate h27 D S a) ∈ q ↔
    globalCoordinateValue h27 D S w (coreCoordinateBaseChange h27 D S w) a ∈ q
  rw [nativeCoreMap_square]

end Iut.SourceFaithful.LocalSourceAssemblyCoreNativeSquare

#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreNativeSquare.localCore_E
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreNativeSquare.nativeCoreMap_coordinate
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreNativeSquare.nativeCoreMap_square
#print axioms Iut.SourceFaithful.LocalSourceAssemblyCoreNativeSquare.nativeCoreMap_contraction
