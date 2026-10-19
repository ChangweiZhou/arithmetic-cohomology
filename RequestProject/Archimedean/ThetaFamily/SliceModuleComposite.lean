module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# A named normalized scalar-extension composite

This isolates the categorical assembly from the concrete chosen-chart ring.
It introduces no geometric hypothesis or altered scalar action.
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

def sliceExtensionAlongEquiv {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (M : ModuleCat R) (N : ModuleCat S)
    (f : M →ₛₗ[e.toRingHom] N) (hf : Function.Bijective f) :
    (ModuleCat.extendScalars e.toRingHom).obj M ≅ N := by
  let g := ModuleCat.semilinearMapAddEquiv e.toRingHom M N f
  let j : M ≅ (ModuleCat.restrictScalars e.toRingHom).obj N :=
    (LinearEquiv.ofBijective g.hom hf).toModuleIso
  exact (ModuleCat.extendScalars e.toRingHom).mapIso j ≪≫
    asIso ((ModuleCat.extendRestrictScalarsAdj e.toRingHom).counit.app N)

theorem sliceExtensionAlongEquiv_one_tmul
    {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (M : ModuleCat R) (N : ModuleCat S)
    (f : M →ₛₗ[e.toRingHom] N) (hf : Function.Bijective f) (m : M) :
    (sliceExtensionAlongEquiv e M N f hf).hom
      ((1 : S) ⊗ₜ[R,e.toRingHom] m) = f m := by
  change (ModuleCat.ExtendRestrictScalarsAdj.Counit.map e.toRingHom)
    ((ModuleCat.extendScalars e.toRingHom).map
      (LinearEquiv.ofBijective
        (ModuleCat.semilinearMapAddEquiv e.toRingHom M N f).hom hf).toModuleIso.hom
      ((1 : S) ⊗ₜ[R,e.toRingHom] m)) = f m
  rw [ModuleCat.ExtendScalars.map_tmul]
  erw [ModuleCat.ExtendRestrictScalarsAdj.Counit.map_hom_apply]
  simp only [TensorProduct.lift.tmul]
  exact one_smul S (f m)

theorem sliceEqToIso_one_tmul
    {R S : Type} [CommRing R] [CommRing S]
    (f g : R →+* S) (h : f = g) (M : ModuleCat R) (m : M) :
    (eqToIso (congrArg (fun a => (ModuleCat.extendScalars a).obj M) h)).hom
      ((1 : S) ⊗ₜ[R,f] m) = (1 : S) ⊗ₜ[R,g] m := by
  subst g
  rfl

theorem sliceCompositeExtension_one_tmul
    {R T S : Type} [CommRing R] [CommRing T] [CommRing S]
    (a : R →+* S) (t : R →+* T) (e : T ≃+* S)
    (h : a = e.toRingHom.comp t) (M : ModuleCat R)
    (J : ModuleCat T) (N : ModuleCat S)
    (k : (ModuleCat.extendScalars t).obj M ≅ J)
    (f : J →ₛₗ[e.toRingHom] N) (hf : Function.Bijective f) (m : M) :
    ((eqToIso (congrArg (fun b => (ModuleCat.extendScalars b).obj M) h) ≪≫
      (ModuleCat.extendScalarsComp t e.toRingHom).app M ≪≫
      (ModuleCat.extendScalars e.toRingHom).mapIso k ≪≫
      sliceExtensionAlongEquiv e J N f hf).hom)
        ((1 : S) ⊗ₜ[R,a] m) = f (k.hom ((1 : T) ⊗ₜ[R,t] m)) := by
  simp only [Iso.trans_hom, CategoryTheory.comp_apply, Functor.mapIso_hom, Iso.app_hom]
  rw [sliceEqToIso_one_tmul, ModuleCat.extendScalarsComp_hom_app_one_tmul]
  erw [ModuleCat.ExtendScalars.map_tmul]
  exact sliceExtensionAlongEquiv_one_tmul e J N f hf _
  all_goals assumption

/-- The scalar-extension composite with opaque ring and module parameters.
Its literal factors are the ones used by `sliceCompositeExtension_one_tmul`. -/
def sliceCompositeExtensionIso
    {R T S : Type} [CommRing R] [CommRing T] [CommRing S]
    (a : R →+* S) (t : R →+* T) (e : T ≃+* S)
    (h : a = e.toRingHom.comp t) (M : ModuleCat R)
    (J : ModuleCat T) (N : ModuleCat S)
    (k : (ModuleCat.extendScalars t).obj M ≅ J)
    (f : J →ₛₗ[e.toRingHom] N) (hf : Function.Bijective f) :
    (ModuleCat.extendScalars a).obj M ≅ N :=
  eqToIso (congrArg (fun b => (ModuleCat.extendScalars b).obj M) h) ≪≫
    (ModuleCat.extendScalarsComp t e.toRingHom).app M ≪≫
    (ModuleCat.extendScalars e.toRingHom).mapIso k ≪≫
    sliceExtensionAlongEquiv e J N f hf

/-- The named composite has the same literal inclusion normalization. -/
theorem sliceCompositeExtensionIso_one_tmul
    {R T S : Type} [CommRing R] [CommRing T] [CommRing S]
    (a : R →+* S) (t : R →+* T) (e : T ≃+* S)
    (h : a = e.toRingHom.comp t) (M : ModuleCat R)
    (J : ModuleCat T) (N : ModuleCat S)
    (k : (ModuleCat.extendScalars t).obj M ≅ J)
    (f : J →ₛₗ[e.toRingHom] N) (hf : Function.Bijective f) (m : M) :
    (sliceCompositeExtensionIso a t e h M J N k f hf).hom
        ((1 : S) ⊗ₜ[R,a] m) = f (k.hom ((1 : T) ⊗ₜ[R,t] m)) :=
  sliceCompositeExtension_one_tmul a t e h M J N k f hf m

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
