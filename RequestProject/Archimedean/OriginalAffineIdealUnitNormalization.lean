import RequestProject.Archimedean.ActualAffineConormalSheaf

/-!
# Literal normalization of the original affine ideal comparison

The categorical-kernel comparison preserves the actual ideal inclusion.
The affine tilde comparison sends a generator back to its original ideal
section, by the unit/counit triangle of the actual tilde adjunction.
These identities normalize the source of the complex conormal comparison;
no section or normalization is supplied as additional data.
-/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {X Y : Scheme.{u}} (i : X ⟶ Y) (U : Y.Opens)

/-- The original kernel-section comparison preserves the literal inclusion. -/
theorem originalIdealSectionsIso_inclusion :
    (originalIdealSectionsIso i U).hom ≫
        ModuleCat.ofHom (RingHom.ker (i.app U).hom).subtype =
      (SheafOfModules.evaluation Y.ringCatSheaf (op U)).map
        (immersionIdealInclusion i) := by
  dsimp only [originalIdealSectionsIso, Iso.trans_hom]
  rw [Category.assoc]
  let ev := SheafOfModules.evaluation Y.ringCatSheaf (op U)
  let f := ev.map (structureSheafMap i)
  change (PreservesKernel.iso ev (structureSheafMap i)).hom ≫
    (ModuleCat.kernelIsoKer f).hom ≫ ModuleCat.ofHom f.hom.ker.subtype =
      ev.map (immersionIdealInclusion i)
  rw [ModuleCat.kernelIsoKer_hom_ker_subtype]
  simp only [PreservesKernel.iso_hom, immersionIdealInclusion]
  exact kernelComparison_comp_ι (structureSheafMap i) ev

/-- On every original section, the comparison returns its actual value in
the ambient structure sheaf. -/
theorem originalIdealSectionsIso_inclusion_apply
    (s : Γ(immersionIdealSheaf i, U)) :
    ((originalIdealSectionsIso i U).hom s).1 =
      (immersionIdealInclusion i).app U s := by
  exact congrArg (fun f => f s) (originalIdealSectionsIso_inclusion i U)

variable [(immersionIdealSheaf i).IsQuasicoherent]

/-- The inverse affine tilde comparison takes a kernel generator to its
original ideal section. Restriction is kept in its genuine composite form
so that the existing affine section comparison applies literally. -/
theorem originalIdealAffineTildeIso_unit (hU : IsAffineOpen U) :
    (tilde.adjunction (R := Γ(Y, U))).unit.app
        (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)) ≫
      (moduleSpecΓFunctor (R := Γ(Y, U))).map
        ((originalIdealAffineTildeIso i U hU).inv ≫
          (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).hom.app
            (immersionIdealSheaf i)) ≫
      (originalAffineSectionsLinearIso (immersionIdealSheaf i) U hU).hom =
        (originalIdealSectionsIso i U).inv := by
  let A := Γ(Y, U)
  let I := immersionIdealSheaf i
  let F := (I.restrict U.ι).restrict hU.isoSpec.inv
  let J := ModuleCat.of A (RingHom.ker (i.app U).hom)
  let R := (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app I
  let S := originalAffineSectionsLinearIso I U hU
  let T := originalIdealSectionsIso i U
  let e : (moduleSpecΓFunctor (R := A)).obj F ≅ J := S ≪≫ T
  haveI := originalRestriction_isQuasicoherent I U.ι
  haveI := originalRestriction_isQuasicoherent (I.restrict U.ι) hU.isoSpec.inv
  haveI : F.IsQuasicoherent := inferInstance
  have h : (tilde.adjunction (R := A)).unit.app J ≫
      (moduleSpecΓFunctor (R := A)).map
        ((tilde.functor A).map e.inv ≫ F.fromTildeΓ) = e.inv :=
    ((tilde.adjunction (R := A)).homEquiv J F).apply_symm_apply e.inv
  have hcompare : (originalIdealAffineTildeIso i U hU).inv ≫ R.hom =
      (tilde.functor A).map e.inv ≫ F.fromTildeΓ := by
    change (R ≪≫ (asIso F.fromTildeΓ).symm ≪≫ (tilde.functor A).mapIso e).inv ≫
      R.hom = _
    simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, asIso_hom,
      Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change (tilde.adjunction (R := A)).unit.app J ≫
      (moduleSpecΓFunctor (R := A)).map
        ((originalIdealAffineTildeIso i U hU).inv ≫ R.hom) ≫ S.hom = T.inv
  rw [hcompare, ← Category.assoc, h]
  simp [e]

end ArithCoh.Archimedean
