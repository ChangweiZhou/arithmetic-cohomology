module

public import RequestProject.ProjectiveTwists.FiniteChartGluing
public import RequestProject.RelativeCanonical.PullbackUnit
public import RequestProject.SerreLambda.PullbackUnitCoherence

/-! Canonical open pullback of the original glued chart coordinates. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ArithCoh.Geom

/-- Canonical pullback of a restricted global sheaf along an inclusion of opens. -/
def sourceOpenRestrictionPullbackIso {X : Scheme.{0}} (L : X.Modules)
    {U V : X.Opens} (h : V ≤ U) :
    (Scheme.Modules.pullback (X.homOfLE h)).obj (L.restrict U.ι) ≅ L.restrict V.ι :=
  (Scheme.Modules.restrictFunctorIsoPullback (X.homOfLE h)).symm.app (L.restrict U.ι) ≪≫
    (Scheme.Modules.restrictFunctorComp (X.homOfLE h) U.ι).symm.app L ≪≫
    (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι h)).app L

private theorem restrictPullbackUnit_app {P Q : Scheme.{0}} (f : P ⟶ Q)
    [IsOpenImmersion f] (V : P.Opens) (s : Γ(Q, f ''ᵁ V)) :
    (pullbackUnitIso f).hom.app V
      (((Scheme.Modules.restrictFunctorIsoPullback f).hom.app
        (SheafOfModules.unit Q.ringCatSheaf)).app V s) =
      (f.appIso V).hom s := by
  change (((Scheme.Modules.restrictFunctorIsoPullback f).hom.app
        (SheafOfModules.unit Q.ringCatSheaf)) ≫ (pullbackUnitIso f).hom).app V s = _
  have he :
      (Scheme.Modules.restrictFunctorIsoPullback f).hom.app
          (SheafOfModules.unit Q.ringCatSheaf) ≫ (pullbackUnitIso f).hom =
      ((Scheme.Modules.restrictAdjunction f).homEquiv _ _).symm
        (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
    apply ((Scheme.Modules.restrictAdjunction f).homEquiv _ _).injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_naturality_right]
    rw [Scheme.Modules.restrictFunctorIsoPullback,
      Adjunction.homEquiv_leftAdjointUniq_hom_app]
    exact (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom)
  rw [he, Adjunction.homEquiv_counit, Scheme.Modules.Hom.comp_app,
    Scheme.Modules.restrictAdjunction_counit_app_app]
  change P.presheaf.map (eqToHom (f.preimage_image_eq V).symm).op
      (f.app (f ''ᵁ V) s) = (f.appIso V).hom s
  rw [Scheme.Hom.appIso_hom]
  rfl

variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens} (g : ChartCocycle U)

/-- The canonical pullback of the original chart frame on a smaller open. -/
def chartRefinedFrame (j : ι) {W : X.Opens} (hW : W ≤ U j) :
    (chartModule U g).restrict W.ι ≅ SheafOfModules.unit W.toScheme.ringCatSheaf :=
  (sourceOpenRestrictionPullbackIso (chartModule U g) hW).symm ≪≫
    (Scheme.Modules.pullback (X.homOfLE hW)).mapIso (chartRestrictIso g j) ≪≫
    pullbackUnitIso (X.homOfLE hW)

private theorem chartRefinedFrame_hom (j : ι) {W : X.Opens} (hW : W ≤ U j) :
    (chartRefinedFrame g j hW).hom =
      (Scheme.Modules.restrictFunctorCongr (X.homOfLE_ι hW)).inv.app (chartModule U g) ≫
      (Scheme.Modules.restrictFunctorComp (X.homOfLE hW) (U j).ι).hom.app
        (chartModule U g) ≫
      (Scheme.Modules.restrictFunctor (X.homOfLE hW)).map (chartRestrictIso g j).hom ≫
      (Scheme.Modules.restrictFunctorIsoPullback (X.homOfLE hW)).hom.app
        (SheafOfModules.unit (U j).toScheme.ringCatSheaf) ≫
      (pullbackUnitIso (X.homOfLE hW)).hom := by
  simp only [chartRefinedFrame, sourceOpenRestrictionPullbackIso, Iso.trans_hom,
    Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, Iso.app_inv,
    Functor.mapIso_hom, Category.assoc]
  rw [← (Scheme.Modules.restrictFunctorIsoPullback (X.homOfLE hW)).hom.naturality_assoc
    (chartRestrictIso g j).hom]

/-- The canonical refined frame on original sections over the smaller open. -/
theorem chartRefinedFrame_top_apply (j : ι) {W : X.Opens} (hW : W ≤ U j)
    (s : Γ(chartModule U g, W)) :
    (chartRefinedFrame g j hW).hom.app ⊤
      ((chartModule U g).presheaf.map (eqToHom W.ι_image_top).op s) =
      W.topIso.inv (chartSections g j hW s) := by
  rw [chartRefinedFrame_hom]
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.restrictFunctorCongr_inv_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app]
  rw [restrictPullbackUnit_app]
  change ((X.homOfLE hW).appIso ⊤).hom
    (chartRestrictApp g j ((X.homOfLE hW) ''ᵁ ⊤)
      ((chartModule U g).presheaf.map _
        ((chartModule U g).presheaf.map _
          ((chartModule U g).presheaf.map _ s)))) = _
  simp only [chartRestrictApp, Scheme.Opens.ι_appIso, Iso.refl_hom]
  rw [Scheme.Hom.appIso_hom', Scheme.homOfLE_appLE]
  change resO (show W.ι ''ᵁ ⊤ ≤ (U j).ι ''ᵁ (X.homOfLE hW) ''ᵁ ⊤ by
      simp only [← Scheme.Hom.comp_image, X.homOfLE_ι hW, le_refl])
    (chartSections g j ((U j).ι_image_le _)
      (chartRes (show (U j).ι ''ᵁ (X.homOfLE hW) ''ᵁ ⊤ ≤
          (X.homOfLE hW ≫ (U j).ι) ''ᵁ ⊤ by simp only [Scheme.Hom.comp_image, le_refl])
        (chartRes (show (X.homOfLE hW ≫ (U j).ι) ''ᵁ ⊤ ≤ W.ι ''ᵁ ⊤ by
            simp only [X.homOfLE_ι hW, le_refl])
          (chartRes W.ι_image_top.le s)))) =
    resO W.ι_image_top.le (chartSections g j hW s)
  simp only [chartSections_apply, chartRes_apply, resO_resO]

/-- The actual refined frames retain the original cocycle transition on top sections. -/
theorem chartRefinedFrame_top_transition (j k : ι) {W : X.Opens}
    (hj : W ≤ U j) (hk : W ≤ U k) (s : Γ(chartModule U g, W)) :
    (chartRefinedFrame g j hj).hom.app ⊤
      ((chartModule U g).presheaf.map (eqToHom W.ι_image_top).op s) =
      W.topIso.inv (resO (le_inf hj hk) (g.transition j k)) •
        (chartRefinedFrame g k hk).hom.app ⊤
          ((chartModule U g).presheaf.map (eqToHom W.ι_image_top).op s) := by
  rw [chartRefinedFrame_top_apply, chartRefinedFrame_top_apply]
  change W.topIso.inv (chartSections g j hj s) =
    W.topIso.inv (resO (le_inf hj hk) (g.transition j k)) *
      W.topIso.inv (chartSections g k hk s)
  rw [chartSections_transition g j k (le_inf hj hk) s, map_mul]

/-- A genuine unit frame makes the top component determine a module-sheaf map. -/
theorem hom_ext_of_unitFrame_top {S : Scheme.{0}} {F G : S.Modules}
    (e : F ≅ SheafOfModules.unit S.ringCatSheaf) (a b : F ⟶ G)
    (h : ∀ s : Γ(F, ⊤), a.app ⊤ s = b.app ⊤ s) : a = b := by
  apply (cancel_epi e.inv).mp
  apply (SheafOfModules.unitHomEquiv G).injective
  let sa := SheafOfModules.unitHomEquiv G (e.inv ≫ a)
  let sb := SheafOfModules.unitHomEquiv G (e.inv ≫ b)
  have ht : sa.val (op (⊤ : S.Opens)) = sb.val (op (⊤ : S.Opens)) :=
    h (e.inv.app ⊤ (1 : Γ(S, ⊤)))
  apply PresheafOfModules.sections_ext
  intro V
  change sa.val V = sb.val V
  rw [← PresheafOfModules.sections_property sa (homOfLE (show V.unop ≤ ⊤ from le_top)).op,
    ← PresheafOfModules.sections_property sb (homOfLE (show V.unop ≤ ⊤ from le_top)).op,
    ht]

/-- The original top-coordinate transition determines the full frame square.
The endomorphism and its scalar action are supplied independently. -/
theorem chartRefinedFrame_transition (j k : ι) {W : X.Opens}
    (hj : W ≤ U j) (hk : W ≤ U k)
    (m : (SheafOfModules.unit W.toScheme.ringCatSheaf : W.toScheme.Modules) ⟶
      SheafOfModules.unit W.toScheme.ringCatSheaf)
    (hm : ∀ x : Γ(W.toScheme, ⊤), Scheme.Modules.Hom.app m ⊤ x =
      W.topIso.inv (resO (le_inf hj hk) (g.transition j k)) • x) :
    (chartRefinedFrame g j hj).hom = (chartRefinedFrame g k hk).hom ≫ m := by
  apply hom_ext_of_unitFrame_top (chartRefinedFrame g k hk)
  intro s
  let s₀ := (chartModule U g).presheaf.map (eqToHom W.ι_image_top.symm).op s
  have hs : (chartModule U g).presheaf.map (eqToHom W.ι_image_top).op s₀ = s := by
    dsimp only [s₀]
    simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      eqToHom_trans, eqToHom_refl, op_id]
    exact ConcreteCategory.congr_hom ((chartModule U g).presheaf.map_id _) s
  have ht := chartRefinedFrame_top_transition g j k hj hk s₀
  rw [hs] at ht
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hm]
  exact ht

end ArithCoh.SerreLambda
