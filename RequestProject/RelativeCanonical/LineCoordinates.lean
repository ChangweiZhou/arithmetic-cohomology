module
public import RequestProject.RelativeCanonical.ModuleRankFrames
public import RequestProject.RelativeCanonical.PullbackLocalFrames
public import RequestProject.RelativeCanonical.ModuleLineCoordinatesCore

/-! Natural scalar coordinates derived from genuine local line-sheaf frames. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
namespace ArithCoh.RelativeCanonical
open ArithCoh.Curves ArithCoh.Geom
variable {X : Scheme.{0}} {F : X.Modules} {U : X.Opens}

/-- A single coproduct summand is the actual structure module. -/
def freeOneIso (R : Sheaf (_root_.Opens.grothendieckTopology X) RingCat.{0}) :
    SheafOfModules.free (R := R) (Fin 1) ≅ SheafOfModules.unit R :=
  coproductUniqueIso (fun _ : Fin 1 => SheafOfModules.unit R)

/-- A rank-one restriction isomorphism supplies scalar coordinates on every subopen. -/
def lineCoordinatesOfRestrictionIso
    (t : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf) :
    ModuleTrivialOn F U := by
  let A := moduleRankFrameOfRestrictionIso (t ≪≫ (freeOneIso _).symm)
  exact {
    e := fun W hW => (A.e W hW).trans (LinearEquiv.funUnique _ _ _)
    res := fun W W' hW h s => A.res W W' hW h s default }

/-! The original scalar transition identities are re-exported from `ModuleLineCoordinatesCore`. -/

end ArithCoh.RelativeCanonical
