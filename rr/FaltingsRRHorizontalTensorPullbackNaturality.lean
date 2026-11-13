import RequestProject.Archimedean.ThetaFamily.FamilyRigidification
import RequestProject.Archimedean.OriginalTensorSectionRefinement

/-! SOURCE ONLY / UNCOMPILED. Naturality and composition for the EXISTING
adjunction-normalized tensor-pullback isomorphism. These are consequences
of its accepted pure-section normalization; no metric, tensor comparison,
or monoidal coherence is supplied as a hypothesis. No builds or tests. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.TwistGeneration
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.ThetaFamily
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

section OriginalFrames
variable {X Y : Scheme.{0}} (f : Y ⟶ X)
  {F G : X.Modules} {ι : Type} (U : ι → X.Opens)
  (A : ∀ i, ModuleTrivialOn F (U i))
  (B : ∀ i, ModuleTrivialOn G (U i)) (hU : (⨆ i, U i) = ⊤)

/-- The existing local normalization holds on every open, by restricting to
the existing frame cover. This is equality of actual sheaf sections. -/
theorem actualRROriginalTensorPullback_unit_tmul
    (W : X.Opens) (x : Γ(F, W)) (y : Γ(G, W)) :
    (originalTensorPullbackIso f U A B hU).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (sheafTensor F G)).app W
        (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y))) =
    sheafTensorSection ((Scheme.Modules.pullback f).obj F)
      ((Scheme.Modules.pullback f).obj G) (f ⁻¹ᵁ W)
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app W x)
        ⊗ₜ[Γ(Y, f ⁻¹ᵁ W)]
       (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G).app W y)) := by
  let T := sheafTensor ((Scheme.Modules.pullback f).obj F)
    ((Scheme.Modules.pullback f).obj G)
  have hc : f ⁻¹ᵁ W ≤ ⨆ i, f ⁻¹ᵁ (W ⊓ U i) := by
    rw [← Scheme.Hom.preimage_iSup]
    exact f.preimage_mono (chartMap_cover U hU W)
  refine TopCat.Sheaf.eq_of_locally_eq' ⟨T.presheaf, T.isSheaf⟩
    (fun i => f ⁻¹ᵁ (W ⊓ U i)) (f ⁻¹ᵁ W)
    (fun i => homOfLE (f.preimage_mono inf_le_left)) hc _ _ (fun i => ?_)
  change moduleRes T (f.preimage_mono inf_le_left) _ =
    moduleRes T (f.preimage_mono inf_le_left) _
  rw [← app_moduleRes (originalTensorPullbackIso f U A B hU).hom]
  change (originalTensorPullbackIso f U A B hU).hom.app (f ⁻¹ᵁ (W ⊓ U i))
      (moduleRes ((Scheme.Modules.pushforward f).obj
        ((Scheme.Modules.pullback f).obj (sheafTensor F G))) inf_le_left
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          (sheafTensor F G)).app W
          (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y)))) = _
  erw [← app_moduleRes ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
    (sheafTensor F G))]
  erw [show moduleRes (sheafTensor F G) inf_le_left
      (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y)) =
      sheafTensorSection F G (W ⊓ U i)
        (moduleRes F inf_le_left x ⊗ₜ[Γ(X, W ⊓ U i)]
          moduleRes G inf_le_left y) from
      sheafTensorSection_restrict F G inf_le_left x y]
  rw [originalTensorPullbackIso_unit_tmul f U A B hU i (W ⊓ U i)
    inf_le_right]
  change _ = T.presheaf.map (homOfLE (f.preimage_mono inf_le_left)).op _
  rw [sheafTensorSection_restrict]
  congr 1
  congr 1
  · exact app_moduleRes ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F)
      inf_le_left x
  · exact app_moduleRes ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G)
      inf_le_left y
end OriginalFrames

/-- The exact comparison used in the signed metric has the same global
normalization. Unfolding only chooses its already fixed genuine frame cover. -/
theorem actualRRLineTensorPullback_unit_tmul
    {X Y : Scheme.{0}} (f : Y ⟶ X) (F G : X.Modules)
    (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (W : X.Opens) (x : Γ(F, W)) (y : Γ(G, W)) :
    (lineTensorPullbackIso f F G hF hG).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (sheafTensor F G)).app W
        (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y))) =
    sheafTensorSection ((Scheme.Modules.pullback f).obj F)
      ((Scheme.Modules.pullback f).obj G) (f ⁻¹ᵁ W)
      ((((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app W x)
        ⊗ₜ[Γ(Y, f ⁻¹ᵁ W)]
       (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G).app W y)) := by
  unfold lineTensorPullbackIso
  apply actualRROriginalTensorPullback_unit_tmul

/-- Pullback morphisms from a genuine tensor line are detected by original
pure sections through the adjunction. No surjectivity of the pullback unit. -/
theorem actualRRTensorPullback_hom_ext
    {X Y : Scheme.{0}} (f : Y ⟶ X) (F G : X.Modules) (T : Y.Modules)
    {u v : (Scheme.Modules.pullback f).obj (sheafTensor F G) ⟶ T}
    (h : ∀ (W : X.Opens) (x : Γ(F, W)) (y : Γ(G, W)),
      u.app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          (sheafTensor F G)).app W
          (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y))) =
      v.app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          (sheafTensor F G)).app W
          (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y)))) : u = v := by
  apply ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv
    (sheafTensor F G) T).injective
  apply sheafTensorSection_hom_ext
  intro W x y
  simpa only [Adjunction.homEquiv_unit] using h W x y

/-- Arbitrary morphisms of genuine lines commute with the exact signed
metric tensor comparison. In particular an E-only ideal functional is valid. -/
theorem actualRRLineTensorPullback_natural
    {X Y : Scheme.{0}} (f : Y ⟶ X) (F G F' G' : X.Modules)
    (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (hF' : LocallyRankOne F') (hG' : LocallyRankOne G')
    (a : F ⟶ F') (b : G ⟶ G') :
    (Scheme.Modules.pullback f).map (sheafTensorMap a b) ≫
      (lineTensorPullbackIso f F' G' hF' hG').hom =
    (lineTensorPullbackIso f F G hF hG).hom ≫
      sheafTensorMap ((Scheme.Modules.pullback f).map a)
        ((Scheme.Modules.pullback f).map b) := by
  apply actualRRTensorPullback_hom_ext f F G _
  intro W x y
  change (lineTensorPullbackIso f F' G' hF' hG').hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullback f).map (sheafTensorMap a b)).app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          (sheafTensor F G)).app W
          (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y)))) =
    (sheafTensorMap ((Scheme.Modules.pullback f).map a)
      ((Scheme.Modules.pullback f).map b)).app (f ⁻¹ᵁ W)
      ((lineTensorPullbackIso f F G hF hG).hom.app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          (sheafTensor F G)).app W
          (sheafTensorSection F G W (x ⊗ₜ[Γ(X, W)] y))))
  rw [pullbackUnit_naturality, sheafTensorSection_map,
    actualRRLineTensorPullback_unit_tmul, actualRRLineTensorPullback_unit_tmul,
    sheafTensorSection_map, pullbackUnit_naturality, pullbackUnit_naturality]

/-- The construction is independent of the genuine frame cover. This
identifies the parent's original chart multiplication with the signed tensor
receiver, rather than replacing either one by a fresh tensor comparison. -/
theorem actualRRLineTensorPullback_eq_original
    {X Y : Scheme.{0}} (f : Y ⟶ X) (F G : X.Modules)
    (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    {ι : Type} (U : ι → X.Opens)
    (A : ∀ i, ModuleTrivialOn F (U i))
    (B : ∀ i, ModuleTrivialOn G (U i)) (hU : (⨆ i, U i) = ⊤) :
    lineTensorPullbackIso f F G hF hG = originalTensorPullbackIso f U A B hU := by
  apply Iso.ext
  apply actualRRTensorPullback_hom_ext f F G _
  intro W x y
  rw [actualRRLineTensorPullback_unit_tmul, actualRROriginalTensorPullback_unit_tmul]

/-- Composition coherence of the actual tensor comparison, proved on the
same original sections using the accepted pullback-composition unit law. -/
theorem actualRRLineTensorPullback_comp
    {X Y Z : Scheme.{0}} (f : Y ⟶ X) (g : Z ⟶ Y)
    (F G : X.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G) :
    ((Scheme.Modules.pullback g).mapIso (lineTensorPullbackIso f F G hF hG) ≪≫
      lineTensorPullbackIso g ((Scheme.Modules.pullback f).obj F)
        ((Scheme.Modules.pullback f).obj G)
        (pullback_locallyRankOne f F hF) (pullback_locallyRankOne f G hG)).hom =
    ((Scheme.Modules.pullbackComp g f).app (sheafTensor F G) ≪≫
      lineTensorPullbackIso (g ≫ f) F G hF hG ≪≫
      sheafTensorIso ((Scheme.Modules.pullbackComp g f).app F).symm
        ((Scheme.Modules.pullbackComp g f).app G).symm).hom := by
  apply (cancel_epi ((Scheme.Modules.pullbackComp g f).inv.app (sheafTensor F G))).mp
  apply actualRRTensorPullback_hom_ext (g ≫ f) F G _
  intro W x y
  simp only [Iso.trans_hom, Functor.mapIso_hom, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply]
  rw [show ∀ z, (((Scheme.Modules.pullbackComp g f).app (sheafTensor F G)).hom).app
      ((g ≫ f) ⁻¹ᵁ W) (((Scheme.Modules.pullbackComp g f).inv.app (sheafTensor F G)).app
        ((g ≫ f) ⁻¹ᵁ W) z) = z from fun z => by
    change ((((Scheme.Modules.pullbackComp g f).app (sheafTensor F G)).inv ≫
      ((Scheme.Modules.pullbackComp g f).app (sheafTensor F G)).hom).app _) z = z
    rw [Iso.inv_hom_id]
    rfl]
  rw [pullbackComp_unit_section]
  erw [pullbackUnit_naturality g (lineTensorPullbackIso f F G hF hG).hom (f ⁻¹ᵁ W)]
  rw [actualRRLineTensorPullback_unit_tmul f F G hF hG W x y]
  erw [actualRRLineTensorPullback_unit_tmul g _ _ _ _ (f ⁻¹ᵁ W)]
  rw [actualRRLineTensorPullback_unit_tmul (g ≫ f) F G hF hG W x y]
  erw [sheafTensorSection_map]
  rw [Iso.symm_hom, Iso.symm_hom, Iso.app_inv, Iso.app_inv, pullbackComp_unit_section,
    pullbackComp_unit_section]
  rfl
end ArithCoh.Faltings.RiemannRochConstruction
