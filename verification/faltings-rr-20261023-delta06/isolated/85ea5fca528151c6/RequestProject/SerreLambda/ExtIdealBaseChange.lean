module

public import RequestProject.SerreLambda.ExtConormalTensorRestriction
public import RequestProject.SerreLambda.ExtAffineTildeUnit

/-! The actual ambient restriction on the actual kernel ideals, its genuine
tensor linearization, and the induced map between the existing tilde models.
The sheaf map's unit is proved to be the actual kernel restriction. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
open scoped ChangeOfRings

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

universe u
variable {X Y : Scheme.{u}} (i : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U)

/-- Actual restriction of an ambient kernel element, with its membership
proved from the actual ideal-sheaf naturality square. -/
def idealKernelCoeffMap :
    RingHom.ker (i.app U).hom →ₛₗ[(Y.presheaf.map (homOfLE h).op).hom]
      RingHom.ker (i.app V).hom where
  toFun x := ⟨(Y.presheaf.map (homOfLE h).op).hom x.val,
    immersionKernel_restriction_le i h x.property⟩
  map_add' x y := Subtype.ext ((Y.presheaf.map (homOfLE h).op).hom.map_add x.val y.val)
  map_smul' r x := Subtype.ext ((Y.presheaf.map (homOfLE h).op).hom.map_mul r x.val)

/-- The same actual map as a morphism into restriction of scalars. -/
def idealKernelRestrictionHom :
    ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom) ⟶
      (ModuleCat.restrictScalars (Y.presheaf.map (homOfLE h).op).hom).obj
        (ModuleCat.of Γ(Y, V) (RingHom.ker (i.app V).hom)) :=
  ModuleCat.semilinearMapAddEquiv _ _ _ (idealKernelCoeffMap i h)

/-- The actual section restriction becomes exactly the actual kernel map
under the already constructed ideal-section isomorphisms. -/
theorem idealSectionsIso_restriction_hom :
    (idealSectionsIso i U).inv ≫ (immersionIdealSheaf i).val.map (homOfLE h).op ≫
      (ModuleCat.restrictScalars (Y.presheaf.map (homOfLE h).op).hom).map
        (idealSectionsIso i V).hom = idealKernelRestrictionHom i h := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact idealSectionsIso_restriction_inv i h x

/-- Tensor linearization through the actual extension/restriction adjunction. -/
def idealKernelBaseChangeMap :
    (ModuleCat.extendScalars (Y.presheaf.map (homOfLE h).op).hom).obj
        (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)) ⟶
      ModuleCat.of Γ(Y, V) (RingHom.ker (i.app V).hom) :=
  ((ModuleCat.extendRestrictScalarsAdj (Y.presheaf.map (homOfLE h).op).hom).homEquiv _ _).symm
    (idealKernelRestrictionHom i h)

/-- Its adjoint is exactly the actual restriction map, by construction. -/
theorem idealKernelBaseChangeMap_unit :
    (ModuleCat.extendRestrictScalarsAdj (Y.presheaf.map (homOfLE h).op).hom).unit.app
        (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)) ≫
      (ModuleCat.restrictScalars (Y.presheaf.map (homOfLE h).op).hom).map
        (idealKernelBaseChangeMap i h) = idealKernelRestrictionHom i h :=
  ((ModuleCat.extendRestrictScalarsAdj (Y.presheaf.map (homOfLE h).op).hom).homEquiv _ _).apply_symm_apply _

/-- Literal tensor coordinates retain the actual restricted ideal element. -/
theorem idealKernelBaseChangeMap_one_tmul (x : RingHom.ker (i.app U).hom) :
    idealKernelBaseChangeMap i h
        ((1 : Γ(Y, V)) ⊗ₜ[Γ(Y, U),(Y.presheaf.map (homOfLE h).op).hom] x) =
      idealKernelCoeffMap i h x := by
  have ht := DFunLike.congr_fun (ModuleCat.hom_ext_iff.mp (idealKernelBaseChangeMap_unit i h)) x
  simpa only [ModuleCat.comp_apply, ModuleCat.extendRestrictScalarsAdj_unit_app_apply] using ht

/-- The actual sheaf map induced by kernel restriction, using the existing
affine tilde/pullback comparison and the actual tensor-linearized map. -/
def idealTildeBaseChangeMap :
    (Scheme.Modules.pullback (Spec.map (Y.presheaf.map (homOfLE h).op))).obj
        (tilde (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))) ⟶
      tilde (ModuleCat.of Γ(Y, V) (RingHom.ker (i.app V).hom)) :=
  (affineTildePullbackIso (Y.presheaf.map (homOfLE h).op)).hom.app _ ≫
    (tilde.functor Γ(Y, V)).map (idealKernelBaseChangeMap i h)

/-- The induced actual tilde map has precisely the actual kernel restriction
as its unit in affine module coordinates. -/
theorem idealTildeBaseChangeMap_unit :
    affineTildeGeometricUnit (Y.presheaf.map (homOfLE h).op)
        (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)) ≫
      (moduleSpecΓFunctor (R := Γ(Y, V)) ⋙
        ModuleCat.restrictScalars (Y.presheaf.map (homOfLE h).op).hom).map
          (idealTildeBaseChangeMap i h) ≫
      (ModuleCat.restrictScalars (Y.presheaf.map (homOfLE h).op).hom).map
        (tilde.isoTop (ModuleCat.of Γ(Y, V) (RingHom.ker (i.app V).hom))).inv =
      idealKernelRestrictionHom i h := by
  let ρ := (Y.presheaf.map (homOfLE h).op).hom
  let K := ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)
  let L := ModuleCat.of Γ(Y, V) (RingHom.ker (i.app V).hom)
  let F := ModuleCat.restrictScalars ρ
  let G := moduleSpecΓFunctor (R := Γ(Y, V))
  let κ := idealKernelBaseChangeMap i h
  have hn := (tilde.toTildeΓNatIso (R := Γ(Y, V))).inv.naturality κ
  change G.map ((tilde.functor Γ(Y, V)).map κ) ≫ (tilde.isoTop L).inv =
    (tilde.isoTop ((ModuleCat.extendScalars ρ).obj K)).inv ≫ κ at hn
  change affineTildeGeometricUnit _ K ≫ (G ⋙ F).map
      ((affineTildePullbackIso _).hom.app K ≫ (tilde.functor Γ(Y, V)).map κ) ≫
        F.map (tilde.isoTop L).inv = _
  rw [Functor.map_comp, Category.assoc]
  change affineTildeGeometricUnit _ K ≫ (G ⋙ F).map ((affineTildePullbackIso _).hom.app K) ≫
    (F.map (G.map ((tilde.functor Γ(Y, V)).map κ)) ≫ F.map (tilde.isoTop L).inv) = _
  rw [← Functor.map_comp, hn, Functor.map_comp]
  have hu := affineTildePullbackIso_unit (Y.presheaf.map (homOfLE h).op) K
  simpa only [Category.assoc] using
    (congrArg (fun k => k ≫ F.map κ) hu).trans (idealKernelBaseChangeMap_unit i h)

end ArithCoh.SerreLambda
