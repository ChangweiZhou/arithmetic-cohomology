module

public import RequestProject.RelativeCanonical.AffinePullback
public import RequestProject.TwistGeneration.AffineKernels
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Original affine sections and insertion quotients

The genuine affine tilde/sections adjunction identifies kernels and cokernels of
quasicoherent sheaf maps. Consequently an actual short exact quasicoherent sheaf
sequence gives a short exact sequence of its original section modules. No sectionwise
surjectivity or target exactness premise is supplied.
-/

@[expose] public section
noncomputable section
universe u
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace ArithCoh.DRR.Divisor

def affineSections_isRightAdjoint (R : CommRingCat.{u}) :
    (moduleSpecΓFunctor (R := R)).IsRightAdjoint :=
  tilde.adjunction.isRightAdjoint

def affineSections_preservesZeroMorphisms (R : CommRingCat.{u}) :
    (moduleSpecΓFunctor (R := R)).PreservesZeroMorphisms where
  map_zero _ _ := rfl

variable {R A : CommRingCat.{u}}

/-- Actual affine pullback of a quasicoherent module remains quasicoherent. -/
theorem affineInsertionPullback_isQuasicoherent (φ : R ⟶ A)
    (N : (Spec R).Modules) [N.IsQuasicoherent] :
    ((Scheme.Modules.pullback (Spec.map φ)).obj N).IsQuasicoherent := by
  haveI := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  let e := ((ArithCoh.RelativeCanonical.affineTildePullbackIso φ).app
      ((moduleSpecΓFunctor (R := R)).obj N)).symm ≪≫
    (Scheme.Modules.pullback (Spec.map φ)).mapIso (asIso N.fromTildeΓ)
  have hQ : (tilde ((ModuleCat.extendScalars φ.hom).obj
      ((moduleSpecΓFunctor (R := R)).obj N))).IsQuasicoherent := inferInstance
  exact (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).prop_of_iso e hQ

/-- The cokernel of the original sheaf map is the tilde of its original section-map cokernel. -/
def affineInsertionCokernelIso {M N : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) :
    tilde (cokernel ((moduleSpecΓFunctor (R := R)).map f)) ≅ cokernel f := by
  haveI := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  haveI := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  exact PreservesCokernel.iso (tilde.functor R) ((moduleSpecΓFunctor (R := R)).map f) ≪≫
    cokernel.mapIso _ f (asIso M.fromTildeΓ) (asIso N.fromTildeΓ)
      (Scheme.Modules.fromTildeΓNatTrans.naturality f)

/-- Quasicoherence of the actual affine cokernel is derived, not supplied. -/
theorem affineInsertionCokernel_isQuasicoherent {M N : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) :
    (cokernel f).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).prop_of_iso
    (affineInsertionCokernelIso f) inferInstance

/-- An epimorphism of actual affine quasicoherent sheaves is surjective on original sections. -/
theorem affineInsertionSections_epi {M N : (Spec R).Modules}
    [M.IsQuasicoherent] [N.IsQuasicoherent] (f : M ⟶ N) [Epi f] :
    Epi ((moduleSpecΓFunctor (R := R)).map f) := by
  haveI := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  haveI := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  have heq : (tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map f) =
      M.fromTildeΓ ≫ f ≫ inv N.fromTildeΓ := by
    apply (cancel_mono N.fromTildeΓ).1
    simpa only [Category.assoc, IsIso.inv_hom_id, Category.comp_id] using
      (Scheme.Modules.fromTildeΓNatTrans.naturality f)
  haveI : Epi ((tilde.functor R).map ((moduleSpecΓFunctor (R := R)).map f)) := by
    rw [heq]
    infer_instance
  exact (tilde.functor R).epi_of_epi_map inferInstance

/-- The original affine section functor preserves this actual quasicoherent short exact row. -/
theorem affineInsertionSections_shortExact (S : ShortComplex (Spec R).Modules)
    (hS : S.ShortExact) [S.X₂.IsQuasicoherent] [S.X₃.IsQuasicoherent] :
    letI := affineSections_preservesZeroMorphisms R
    (S.map (moduleSpecΓFunctor (R := R))).ShortExact := by
  letI := affineSections_preservesZeroMorphisms R
  letI := affineSections_isRightAdjoint R
  haveI := hS.mono_f
  haveI := hS.epi_g
  exact
    { exact := hS.exact.map_of_mono_of_preservesKernel _ inferInstance inferInstance
      mono_f := by dsimp; infer_instance
      epi_g := affineInsertionSections_epi S.g }

end ArithCoh.DRR.Divisor
