module
public import RequestProject.RelativeCanonical.ModuleRankFrames
public import RequestProject.RelativeCanonical.PullbackLocalFrames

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

lemma ModuleTrivialOn.symm_res (A : ModuleTrivialOn F U)
    (W W' : X.Opens) (hW : W ≤ U) (h : W' ≤ W) (s : Γ(X, W)) :
    F.presheaf.map (homOfLE h).op ((A.e W hW).symm s) =
      (A.e W' (h.trans hW)).symm (resO h s) := by
  apply (A.e W' (h.trans hW)).injective
  rw [A.res W W' hW h, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

/-- Scalar coordinate change on an arbitrary common subopen. -/
def lineTransition (A : ModuleTrivialOn F U) {V : X.Opens}
    (B : ModuleTrivialOn F V) (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V) : Γ(X,W) :=
  A.e W hU ((B.e W hV).symm 1)

lemma lineTransition_apply (A : ModuleTrivialOn F U) {V : X.Opens}
    (B : ModuleTrivialOn F V) (W : X.Opens) (hU : W ≤ U) (hV : W ≤ V)
    (s : Γ(F,W)) :
    A.e W hU s = lineTransition A B W hU hV * B.e W hV s := by
  have h : s = (B.e W hV s) • (B.e W hV).symm 1 := by
    apply (B.e W hV).injective
    simp
  calc
    A.e W hU s = A.e W hU ((B.e W hV s) • (B.e W hV).symm 1) := congrArg _ h
    _ = (B.e W hV s) * lineTransition A B W hU hV := by
      rw [map_smul]; rfl
    _ = _ := mul_comm _ _

lemma lineTransition_res (A : ModuleTrivialOn F U) {V : X.Opens}
    (B : ModuleTrivialOn F V) (W W' : X.Opens) (hU : W ≤ U) (hV : W ≤ V)
    (h : W' ≤ W) :
    resO h (lineTransition A B W hU hV) =
      lineTransition A B W' (h.trans hU) (h.trans hV) := by
  unfold lineTransition
  rw [← A.res W W' hU h, ModuleTrivialOn.symm_res, map_one]

end ArithCoh.RelativeCanonical
