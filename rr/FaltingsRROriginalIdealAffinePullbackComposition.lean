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
  have n1 : ∀ {A B : (Spec Γ(Y, U)).Modules} (m : A ⟶ B),
      (Scheme.Modules.pullback (Spec.map ε)).map ((Scheme.Modules.pullback (Spec.map δ)).map m) ≫
        (Scheme.Modules.pullbackComp (Spec.map ε) (Spec.map δ)).hom.app B =
      (Scheme.Modules.pullbackComp (Spec.map ε) (Spec.map δ)).hom.app A ≫
        (Scheme.Modules.pullback (Spec.map ε ≫ Spec.map δ)).map m :=
    fun m => (Scheme.Modules.pullbackComp (Spec.map ε) (Spec.map δ)).hom.naturality m
  have n2 : ∀ {A B : (Spec Γ(Y, U)).Modules} (m : A ⟶ B),
      (Scheme.Modules.pullback (Spec.map ε ≫ Spec.map δ)).map m ≫
        (Scheme.Modules.pullbackCongr hpq).hom.app B =
      (Scheme.Modules.pullbackCongr hpq).hom.app A ≫
        (Scheme.Modules.pullback (Spec.map (δ ≫ ε))).map m :=
    fun m => (Scheme.Modules.pullbackCongr hpq).hom.naturality m
  have ha := originalPullbackComp_assoc_inv (Spec.map ε) (Spec.map δ) hU.fromSpec
    (immersionIdealSheaf i)
  have hg := originalPullbackComp_congr_left hpq hU.fromSpec (immersionIdealSheaf i)
  dsimp only [originalIdealAffinePullbackIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.app_inv]
  simp only [Functor.map_comp, Category.assoc]
  rw [affineTildePullbackIso_comp]
  rw [reassoc_of% (n1 (B := (tilde.functor Γ(Y, U)).obj (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))) (originalIdealAffineTildeIso i U hU).hom),
    reassoc_of% (n1 ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app
      (immersionIdealSheaf i))),
    reassoc_of% (n2 (B := (tilde.functor Γ(Y, U)).obj (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))) (originalIdealAffineTildeIso i U hU).hom),
    reassoc_of% (n2 ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app
      (immersionIdealSheaf i))),
    ← reassoc_of% ha, reassoc_of% hg]

end ArithCoh.Faltings.RiemannRochConstruction
