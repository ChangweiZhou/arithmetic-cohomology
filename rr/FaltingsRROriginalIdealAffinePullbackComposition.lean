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
    NatTrans.id_app, Category.id_comp]
  exact Category.comp_id _

/-- Naturality of the composite comparison followed by a congruence. -/
private theorem originalPullbackCompCongr_naturality
    {S T W : Scheme.{0}} (a : S ⟶ T) (b : T ⟶ W) {d : S ⟶ W} (h : a ≫ b = d)
    {M N : W.Modules} (m : M ⟶ N) :
    (Scheme.Modules.pullback a).map ((Scheme.Modules.pullback b).map m) ≫
        (Scheme.Modules.pullbackComp a b).hom.app N ≫
          (Scheme.Modules.pullbackCongr h).hom.app N =
      (Scheme.Modules.pullbackComp a b).hom.app M ≫
        (Scheme.Modules.pullbackCongr h).hom.app M ≫
          (Scheme.Modules.pullback d).map m := by
  subst h
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom,
    NatTrans.id_app, Category.comp_id]
  exact (Scheme.Modules.pullbackComp a b).hom.naturality m

/-- The congruence comparison only depends on the composite, not on how its
bracketing was presented. -/
private theorem originalPullbackCongr_assoc_app
    {S T W V : Scheme.{0}} (a : S ⟶ T) (b : T ⟶ W) (c : W ⟶ V) {d : S ⟶ V}
    (p₁ : (a ≫ b) ≫ c = d) (p₂ : a ≫ b ≫ c = d) (M : V.Modules) :
    (Scheme.Modules.pullbackCongr p₁).hom.app M =
      (Scheme.Modules.pullbackCongr p₂).hom.app M := rfl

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
  have hpq : Spec.map ε ≫ Spec.map δ = Spec.map (δ ≫ ε) := (Spec.map_comp δ ε).symm
  have ha := originalPullbackComp_assoc_inv (Spec.map ε) (Spec.map δ) hU.fromSpec
    (immersionIdealSheaf i)
  have hg := originalPullbackComp_congr_left hpq hU.fromSpec (immersionIdealSheaf i)
  dsimp only [originalIdealAffinePullbackIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.app_inv]
  simp only [Functor.map_comp, Category.assoc]
  rw [affineTildePullbackIso_comp]
  rw [reassoc_of% (originalPullbackCompCongr_naturality (Spec.map ε) (Spec.map δ)
      (Spec.map_comp δ ε).symm
      (N := (tilde.functor Γ(Y, U)).obj (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)))
      (originalIdealAffineTildeIso i U hU).hom)]
  rw [reassoc_of% (originalPullbackCompCongr_naturality (Spec.map ε) (Spec.map δ)
      (Spec.map_comp δ ε).symm
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app (immersionIdealSheaf i)))]
  rw [← reassoc_of% ha]
  slice_lhs 2 3 => rw [(originalPullbackComp_congr_left (Spec.map_comp δ ε).symm hU.fromSpec (immersionIdealSheaf i))]
  slice_rhs 2 2 => rw [← originalPullbackCongr_assoc_app (Spec.map ε) (Spec.map δ) hU.fromSpec
    (congrArg (fun t => t ≫ hU.fromSpec) (Spec.map_comp δ ε).symm)]

end ArithCoh.Faltings.RiemannRochConstruction
