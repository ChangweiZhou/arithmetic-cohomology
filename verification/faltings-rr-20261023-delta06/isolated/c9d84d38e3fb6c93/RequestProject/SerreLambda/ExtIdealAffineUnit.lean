module

public import RequestProject.RelativeCanonical.AffineIdealModel
public import RequestProject.SerreLambda.ExtIdealRestriction
public import RequestProject.SerreLambda.ExtAffineTildeUnit

/-! The existing affine ideal tilde comparison is the adjoint of the actual
section-to-kernel identification. This identifies its map on the tilde unit
and makes it usable in the concrete chart-restriction square. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)
  [(immersionIdealSheaf i).IsQuasicoherent]

/-- Actual sections on the affine Spec chart, identified with the actual
embedding kernel by restriction composition and the existing section maps. -/
def idealAffineSectionsIso (U : Y.Opens) (hU : IsAffineOpen U) :
    (moduleSpecΓFunctor (R := Γ(Y, U))).obj
      ((immersionIdealSheaf i).restrict hU.fromSpec) ≅
      ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom) :=
  (moduleSpecΓFunctor (R := Γ(Y, U))).mapIso
      ((Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app (immersionIdealSheaf i)) ≪≫
    ArithCoh.ClosedImmersion.affineOpenSectionsLinearIso (immersionIdealSheaf i) U hU ≪≫
    idealSectionsIso i U

/-- The inverse of the existing affineIdealTildeIso is the actual adjoint
of the inverse actual section comparison. -/
theorem idealAffineTildeIso_unit (U : Y.Opens) (hU : IsAffineOpen U) :
    (tilde.adjunction (R := Γ(Y, U))).unit.app
        (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)) ≫
      (moduleSpecΓFunctor (R := Γ(Y, U))).map (idealAffineTildeIso i U hU).inv =
        (idealAffineSectionsIso i U hU).inv := by
  let M := immersionIdealSheaf i
  let F := (M.restrict U.ι).restrict hU.isoSpec.inv
  let a := (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app M
  let e := ArithCoh.ClosedImmersion.affineOpenSectionsLinearIso M U hU ≪≫ idealSectionsIso i U
  let G := moduleSpecΓFunctor (R := Γ(Y, U))
  let adj := tilde.adjunction (R := Γ(Y, U))
  change adj.unit.app _ ≫ G.map ((tilde.functor Γ(Y, U)).map e.inv ≫
      F.fromTildeΓ ≫ a.inv) = e.inv ≫ G.map a.inv
  rw [Functor.map_comp, Functor.map_comp]
  have hn := adj.unit.naturality e.inv
  change e.inv ≫ adj.unit.app _ =
    adj.unit.app _ ≫ G.map ((tilde.functor Γ(Y, U)).map e.inv) at hn
  rw [← Category.assoc, ← hn, Category.assoc]
  have ht := adj.right_triangle_components F
  change adj.unit.app _ ≫ G.map F.fromTildeΓ = 𝟙 _ at ht
  simpa only [Category.assoc, Category.id_comp] using
    congrArg (fun k : G.obj F ⟶ G.obj F => e.inv ≫ k ≫ G.map a.inv) ht

/-- In actual affine-section coordinates, the geometric image of a kernel
element under the existing tilde comparison is that same kernel element. -/
theorem idealAffineTildeIso_unit_coordinates (U : Y.Opens) (hU : IsAffineOpen U) :
    (tilde.adjunction (R := Γ(Y, U))).unit.app
        (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)) ≫
      (moduleSpecΓFunctor (R := Γ(Y, U))).map (idealAffineTildeIso i U hU).inv ≫
        (idealAffineSectionsIso i U hU).hom = 𝟙 _ := by
  rw [← Category.assoc, idealAffineTildeIso_unit, Iso.inv_hom_id]

end ArithCoh.SerreLambda
