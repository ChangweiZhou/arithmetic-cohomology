import RequestProject.Archimedean.ActualAffineConormalSheaf
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-! On the original affine chart, the canonical ideal comparison carries
original sections to their literal kernel coordinates via the actual tilde
adjunction unit. No normalization of that comparison is assumed. -/

noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean
universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y)
  [(immersionIdealSheaf i).IsQuasicoherent]

theorem originalIdealAffineTildeIso_top (U : Y.Opens) (hU : IsAffineOpen U) :
    (moduleSpecΓFunctor (R := Γ(Y, U))).map
        (originalIdealAffineTildeIso i U hU).hom =
      (moduleSpecΓFunctor (R := Γ(Y, U))).map
          ((Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app
            (immersionIdealSheaf i)).hom ≫
        (originalAffineSectionsLinearIso (immersionIdealSheaf i) U hU).hom ≫
        (originalIdealSectionsIso i U).hom ≫
        (tilde.isoTop (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))).hom := by
  let I := immersionIdealSheaf i
  let F := (I.restrict U.ι).restrict hU.isoSpec.inv
  let G := moduleSpecΓFunctor (R := Γ(Y, U))
  let E := originalAffineSectionsLinearIso I U hU ≪≫ originalIdealSectionsIso i U
  haveI := originalRestriction_isQuasicoherent I U.ι
  haveI := originalRestriction_isQuasicoherent (I.restrict U.ι) hU.isoSpec.inv
  haveI : F.IsQuasicoherent := inferInstance
  haveI : IsIso ((tilde.adjunction (R := Γ(Y, U))).counit.app F) :=
    (show IsIso F.fromTildeΓ from inferInstance)
  have h : G.map (asIso F.fromTildeΓ).inv = (tilde.isoTop (G.obj F)).hom := by
    change G.map (inv ((tilde.adjunction (R := Γ(Y, U))).counit.app F)) = _
    rw [Functor.map_inv, (tilde.adjunction (R := Γ(Y, U))).inv_counit_map]
    rfl
  have hn : (tilde.isoTop (G.obj F)).hom ≫
      G.map ((tilde.functor Γ(Y, U)).map E.hom) =
      E.hom ≫ (tilde.isoTop (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))).hom :=
    ((tilde.toTildeΓNatIso (R := Γ(Y, U))).hom.naturality E.hom).symm
  change G.map
      (((Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app I).hom ≫
        (asIso F.fromTildeΓ).inv ≫ (tilde.functor Γ(Y, U)).map E.hom) = _
  rw [Functor.map_comp, Functor.map_comp, h]
  rw [hn]
  simp only [E, I, G, Iso.trans_hom, Category.assoc]

end ArithCoh.Archimedean
