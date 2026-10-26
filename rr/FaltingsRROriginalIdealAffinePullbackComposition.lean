import FaltingsRROriginalIdealAffinePullback
import RequestProject.Archimedean.AffineTildePullbackComposition

/-! SOURCE ONLY / UNCOMPILED. Composition for the SAME original affine
ideal presentation. The second affine map may be a stalk map. No restriction
functor or open-immersion instance is used for that second map. -/
noncomputable section
open AlgebraicGeometry CategoryTheory
open ArithCoh.Archimedean ArithCoh.RelativeCanonical
namespace ArithCoh.Faltings.RiemannRochConstruction

private theorem originalPullbackComp_congr_left
    {X Y Z : Scheme.{0}} {p p' : X ⟶ Y} (h : p = p')
    (q : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackComp p q).inv.app M ≫
      (Scheme.Modules.pullbackCongr h).hom.app ((Scheme.Modules.pullback q).obj M) =
    (Scheme.Modules.pullbackCongr (congrArg (fun t => t ≫ q) h)).hom.app M ≫
      (Scheme.Modules.pullbackComp p' q).inv.app M := by
  subst p'
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.id_comp, Category.comp_id]

/-- The original ideal receiver after two prescribed scalar maps is its
single composite receiver followed by the canonical tensor associator. -/
theorem originalIdealAffinePullbackIso_comp
    {X Y : Scheme.{0}} (i : X ⟶ Y)
    [(immersionIdealSheaf i).IsQuasicoherent]
    (U : Y.Opens) (hU : IsAffineOpen U)
    {D A : CommRingCat.{0}} (δ : Γ(Y,U) ⟶ D) (ε : D ⟶ A) :
    (Scheme.Modules.pullback (Spec.map ε)).map
        (originalIdealAffinePullbackIso i U hU δ).hom ≫
      (affineTildePullbackIso ε).hom.app
        ((ModuleCat.extendScalars δ.hom).obj
          (ModuleCat.of Γ(Y,U) (RingHom.ker (i.app U).hom))) =
    (Scheme.Modules.pullbackComp (Spec.map ε)
      (Spec.map δ ≫ hU.fromSpec)).hom.app (immersionIdealSheaf i) ≫
      (Scheme.Modules.pullbackCongr
        (show Spec.map ε ≫ (Spec.map δ ≫ hU.fromSpec) =
            Spec.map (δ ≫ ε) ≫ hU.fromSpec by
          rw [Spec.map_comp, Category.assoc])).hom.app (immersionIdealSheaf i) ≫
      (originalIdealAffinePullbackIso i U hU (δ ≫ ε)).hom ≫
      (tilde.functor A).map
        ((ModuleCat.extendScalarsComp δ.hom ε.hom).hom.app
          (ModuleCat.of Γ(Y,U) (RingHom.ker (i.app U).hom))) := by
  let I := immersionIdealSheaf i
  let J := ModuleCat.of Γ(Y,U) (RingHom.ker (i.app U).hom)
  let e := (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).symm.app I ≪≫
    originalIdealAffineTildeIso i U hU
  let p := Spec.map ε
  let q := Spec.map δ
  let q' := Spec.map (δ ≫ ε)
  have hpq : p ≫ q = q' := (Spec.map_comp δ ε).symm
  have hn := (Scheme.Modules.pullbackComp p q).hom.naturality e.hom
  have hc := (Scheme.Modules.pullbackCongr hpq).hom.naturality e.hom
  have ha := originalPullbackComp_assoc_inv p q hU.fromSpec I
  have hg := originalPullbackComp_congr_left hpq hU.fromSpec I
  dsimp only [originalIdealAffinePullbackIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  simp only [Functor.map_comp, Category.assoc]
  rw [affineTildePullbackIso_comp]
  simp only [Category.assoc]
  rw [reassoc_of% hn]
  rw [← reassoc_of% ha]
  simp only [Category.assoc]
  rw [reassoc_of% hc]
  rw [reassoc_of% hg]
  simp only [Category.assoc]
  rfl

end ArithCoh.Faltings.RiemannRochConstruction
