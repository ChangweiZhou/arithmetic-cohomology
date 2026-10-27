import Iut.SourceFaithful.Algebra.SourceSectionComposition
/-! SOURCE ONLY. Composition of explicit local coefficient pullbacks. The
concrete all-level application supplies every frame formula from its proved
powerAdjoint_frame; no source compatibility is assumed by the actual target. -/
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.TwistCoefficientComposition
open PullbackTwistCounitKernel SourceSectionComposition
variable {X Y Z : LocallyRingedSpace.{u}} (f : Y ⟶ X) (g : Z ⟶ Y)
  {U : ℤ → Opens X.toPresheafedSpace} {V : ℤ → Opens Y.toPresheafedSpace}
  {W : ℤ → Opens Z.toPresheafedSpace}
  (hV : ∀ i, V i ≤ sourcePreimage f (U i))
  (hW : ∀ i, W i ≤ sourcePreimage g (V i))

private theorem unit_res {T : LocallyRingedSpace.{u}} {A : Opens T.toPresheafedSpace}
    (r : (SheafOfModules.unit T.ringSheaf).val.obj (op A))
    (B : Opens T.toPresheafedSpace) (h : B ≤ A) :
    modRes r B h = TopCat.Presheaf.restrictOpen (F := T.presheaf) r B h := rfl

def pulledCoeff {a : ModCocycle U} {A : Opens X.toPresheafedSpace}
    (s : (modTwist (SheafOfModules.unit X.ringSheaf) a).val.obj (op A)) (i : ℤ) :=
  modRes (N := SheafOfModules.unit Y.ringSheaf) (sourceSection f (modTwistComp s i))
    (sourcePreimage f A ⊓ V i) (inf_le_inf le_rfl (hV i))

/-- There is no alternative map with the same local coefficient pullback:
actual composition of the two such maps equals the direct one. -/
theorem coefficientHom_comp (a : ModCocycle U) (b : ModCocycle V) (c : ModCocycle W)
    (Φ : modTwist (SheafOfModules.unit X.ringSheaf) a ⟶
      (SheafOfModules.pushforward f.toRingSheafHom).obj
        (modTwist (SheafOfModules.unit Y.ringSheaf) b))
    (Ψ : modTwist (SheafOfModules.unit Y.ringSheaf) b ⟶
      (SheafOfModules.pushforward g.toRingSheafHom).obj
        (modTwist (SheafOfModules.unit Z.ringSheaf) c))
    (Θ : modTwist (SheafOfModules.unit X.ringSheaf) a ⟶
      (SheafOfModules.pushforward (g ≫ f).toRingSheafHom).obj
        (modTwist (SheafOfModules.unit Z.ringSheaf) c))
    (hΦ : ∀ A s i, modTwistComp (Φ.val.app (op A) s) i = pulledCoeff f hV s i)
    (hΨ : ∀ A s i, modTwistComp (Ψ.val.app (op A) s) i = pulledCoeff g hW s i)
    (hΘ : ∀ A s i, modTwistComp (Θ.val.app (op A) s) i =
      pulledCoeff (g ≫ f) (fun i ↦ (hW i).trans ((Opens.map g.base).monotone (hV i))) s i) :
    Φ ≫ (SheafOfModules.pushforward f.toRingSheafHom).map Ψ ≫
      (SheafOfModules.pushforwardComp f.toRingSheafHom g.toRingSheafHom).hom.app
        (modTwist (SheafOfModules.unit Z.ringSheaf) c) = Θ := by
  apply modHom_ext
  intro A s
  apply modTwist_ext
  intro i
  let t := Φ.val.app (op A) s
  let t' := ((SheafOfModules.pushforward f.toRingSheafHom).map Ψ).val.app (op A) t
  have hp := PresheafOfModules.pushforward_map_app_apply f.toRingSheafHom.hom
    Ψ.val (op A) t
  have hi := SheafOfModules.pushforwardComp_hom_app_val_app f.toRingSheafHom g.toRingSheafHom
    (modTwist (SheafOfModules.unit Z.ringSheaf) c) (op A) t'
  have hm := congrArg (fun z ↦ modTwistComp z i) (hi.trans hp)
  refine hm.trans ((hΨ (sourcePreimage f A) t i).trans ?_)
  refine Eq.trans ?_ (hΘ A s i).symm
  have hf := hΦ A s i
  have ht := congrArg (fun z ↦ modRes (N := SheafOfModules.unit Z.ringSheaf)
    (sourceSection g z) (sourcePreimage g (sourcePreimage f A) ⊓ W i)
      (inf_le_inf le_rfl (hW i))) hf
  simpa only [t, pulledCoeff, unit_res, sourceSection_res, yres_res,
    sourceSection_comp, sourcePreimage_comp] using ht
/-- Reindex the SAME pushforward along a proved equality of actual maps. -/
def pushforwardCongr {t t' : Z ⟶ X} (h : t = t') :
    SheafOfModules.pushforward t.toRingSheafHom ≅
      SheafOfModules.pushforward t'.toRingSheafHom :=
  eqToIso (congrArg (fun k : Z ⟶ X ↦ SheafOfModules.pushforward k.toRingSheafHom) h)

/-- Equality of the base maps is supplied by the already checked original
sourceLevel_comp in the concrete consumer, not a new compatibility premise. -/
theorem coefficientHom_comp_of_eq (t : Z ⟶ X) (ht : g ≫ f = t)
    (hT : ∀ i, W i ≤ sourcePreimage t (U i))
    (a : ModCocycle U) (b : ModCocycle V) (c : ModCocycle W)
    (Φ : modTwist (SheafOfModules.unit X.ringSheaf) a ⟶
      (SheafOfModules.pushforward f.toRingSheafHom).obj
        (modTwist (SheafOfModules.unit Y.ringSheaf) b))
    (Ψ : modTwist (SheafOfModules.unit Y.ringSheaf) b ⟶
      (SheafOfModules.pushforward g.toRingSheafHom).obj
        (modTwist (SheafOfModules.unit Z.ringSheaf) c))
    (Θ : modTwist (SheafOfModules.unit X.ringSheaf) a ⟶
      (SheafOfModules.pushforward t.toRingSheafHom).obj
        (modTwist (SheafOfModules.unit Z.ringSheaf) c))
    (hΦ : ∀ A s i, modTwistComp (Φ.val.app (op A) s) i = pulledCoeff f hV s i)
    (hΨ : ∀ A s i, modTwistComp (Ψ.val.app (op A) s) i = pulledCoeff g hW s i)
    (hΘ : ∀ A s i, modTwistComp (Θ.val.app (op A) s) i = pulledCoeff t hT s i) :
    Φ ≫ (SheafOfModules.pushforward f.toRingSheafHom).map Ψ ≫
      (SheafOfModules.pushforwardComp f.toRingSheafHom g.toRingSheafHom).hom.app
        (modTwist (SheafOfModules.unit Z.ringSheaf) c) ≫
      (pushforwardCongr ht).hom.app (modTwist (SheafOfModules.unit Z.ringSheaf) c) = Θ := by
  cases ht
  change Φ ≫ (SheafOfModules.pushforward f.toRingSheafHom).map Ψ ≫
    (SheafOfModules.pushforwardComp f.toRingSheafHom g.toRingSheafHom).hom.app
      (modTwist (SheafOfModules.unit Z.ringSheaf) c) ≫ 𝟙 _ = Θ
  exact (congrArg (fun z ↦ Φ ≫ (SheafOfModules.pushforward f.toRingSheafHom).map Ψ ≫ z)
    (Category.comp_id ((SheafOfModules.pushforwardComp f.toRingSheafHom g.toRingSheafHom).hom.app
      (modTwist (SheafOfModules.unit Z.ringSheaf) c)))).trans
        (coefficientHom_comp f g hV hW a b c Φ Ψ Θ hΦ hΨ hΘ)

end Iut.SourceFaithful.TwistCoefficientComposition
#print axioms Iut.SourceFaithful.TwistCoefficientComposition.coefficientHom_comp
#print axioms Iut.SourceFaithful.TwistCoefficientComposition.coefficientHom_comp_of_eq
