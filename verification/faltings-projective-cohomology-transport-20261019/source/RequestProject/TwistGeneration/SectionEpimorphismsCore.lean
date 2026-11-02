module
public import RequestProject.ClosedImmersion.AffineQuasicoherent
public import RequestProject.ClosedImmersion.CoherenceDescent

/-! Actual epimorphisms from affine section surjectivity and open-cover descent. -/
@[expose] public section
noncomputable section
universe u
open CategoryTheory Limits AlgebraicGeometry Opposite TopologicalSpace
namespace ArithCoh.TwistGeneration

variable {R : CommRingCat.{u}}
/-- A map between genuine affine quasicoherent sheaves is epi when its actual section map is onto. -/
theorem affine_epi_of_surjective_sections {M N : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N)
    (hf : Function.Surjective ((moduleSpecΓFunctor (R := R)).map f)) : Epi f := by
  haveI : IsIso M.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  haveI : IsIso N.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  haveI : Epi ((moduleSpecΓFunctor (R := R)).map f) := (ModuleCat.epi_iff_surjective _).mpr hf
  haveI : Epi ((tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map f)) := inferInstance
  have hn := (Scheme.Modules.fromTildeΓNatTrans (R := R)).naturality f
  change (tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map f) ≫ N.fromTildeΓ =
    M.fromTildeΓ ≫ f at hn
  haveI : Epi (M.fromTildeΓ ≫ f) := by
    rw [← hn]
    infer_instance
  exact epi_of_epi M.fromTildeΓ f

variable {X : Scheme.{u}} {M N : X.Modules}

/-- Actual module-sheaf epimorphy descends from the over sites of an open cover. -/
theorem epi_of_over_cover {I : Type u} (U : I → X.Opens) (hU : (⨆ i, U i) = ⊤)
    (f : M ⟶ N)
    [∀ i, Epi ((SheafOfModules.overFunctor X.ringCatSheaf (U i)).map f)] : Epi f := by
  constructor
  intro Z g h hgh
  have heq (i : I) :
      (SheafOfModules.overFunctor X.ringCatSheaf (U i)).map g =
        (SheafOfModules.overFunctor X.ringCatSheaf (U i)).map h := by
    apply (cancel_epi ((SheafOfModules.overFunctor X.ringCatSheaf (U i)).map f)).mp
    simpa only [← CategoryTheory.Functor.map_comp] using
      congrArg ((SheafOfModules.overFunctor X.ringCatSheaf (U i)).map) hgh
  apply (Scheme.Modules.toPresheaf X).map_injective
  ext W s
  change Γ(N, W) at s
  have hcov : W ≤ ⨆ i, W ⊓ U i := by
    simp_rw [inf_comm W]
    rw [← iSup_inf_eq, hU, top_inf_eq]
  apply TopCat.Sheaf.eq_of_locally_eq' ⟨Z.presheaf, Z.isSheaf⟩
    (fun i => W ⊓ U i) W (fun i => homOfLE inf_le_left) hcov
  intro i
  let a : W ⊓ U i ⟶ W := homOfLE inf_le_left
  let b : Over (U i) := Over.mk (homOfLE (inf_le_right : W ⊓ U i ≤ U i))
  have hi := congrArg (fun k : N.over (U i) ⟶ Z.over (U i) =>
      (k.val.app (op b)).hom (N.presheaf.map a.op s)) (heq i)
  change g.app (W ⊓ U i) (N.presheaf.map a.op s) =
    h.app (W ⊓ U i) (N.presheaf.map a.op s) at hi
  have hg := congrArg (fun k : Γ(N, W) ⟶ Γ(Z, W ⊓ U i) => k s)
    (g.mapPresheaf.naturality a.op)
  have hh := congrArg (fun k : Γ(N, W) ⟶ Γ(Z, W ⊓ U i) => k s)
    (h.mapPresheaf.naturality a.op)
  exact hg.symm.trans (hi.trans hh)

/-- Equivalent actual open-subscheme restrictions detect epimorphisms jointly. -/
theorem epi_of_restrict_cover {I : Type u} (U : I → X.Opens) (hU : (⨆ i, U i) = ⊤)
    (f : M ⟶ N)
    [∀ i, Epi ((Scheme.Modules.restrictFunctor (U i).ι).map f)] : Epi f := by
  haveI (i : I) : Epi ((SheafOfModules.overFunctor X.ringCatSheaf (U i)).map f) := by
    let e := Scheme.Modules.overFunctorEquiv (U i)
    apply (Scheme.Modules.overEquiv (U i)).functor.epi_of_epi_map
    apply (epi_comp_iff_of_isIso _ (e.hom.app N)).mp
    change Epi ((SheafOfModules.overFunctor X.ringCatSheaf (U i) ⋙
      (Scheme.Modules.overEquiv (U i)).functor).map f ≫ e.hom.app N)
    rw [e.hom.naturality f]
    infer_instance
  exact epi_of_over_cover U hU f

end ArithCoh.TwistGeneration
