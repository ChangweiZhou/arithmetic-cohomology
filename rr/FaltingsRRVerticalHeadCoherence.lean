import FaltingsRRVerticalFixedPositiveHead
import FaltingsRRActualVerticalFoldHead
import RequestProject.DRR.HorizontalIteration.TensorCancellation
import RequestProject.Archimedean.RankOneTildeTensorNormalization

/-! SOURCE ONLY / UNCOMPILED. The exact monoidal comparison required by the
fixed finite06 vertical prime-power fold. The local multiplication below is
the existing tensorAssocLineIso chart body, not a supplied coherence/isometry.
No alternative norm or divisor presentation is introduced. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration ArithCoh.Archimedean
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.RankOneTildeTensorComparison
open scoped Classical TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

def verticalAssocCover {X : Scheme.{0}}
    (F G H : X.Modules) (hF : LocallyRankOne F)
    (hG : LocallyRankOne G) (hH : LocallyRankOne H) (t : X) : X.Opens :=
  (commonFrames F G hF hG).U t ⊓ (localFrames_of_locallyRankOne H hH t).choose

/-- Literal existing associator on original section triples. -/
theorem verticalAssoc_section {X : Scheme.{0}}
    (F G H : X.Modules) (hF : LocallyRankOne F)
    (hG : LocallyRankOne G) (hH : LocallyRankOne H)
    (t : X) (W : X.Opens) (hWV : W ≤ verticalAssocCover F G H hF hG hH t)
    (x : Γ(F,W)) (y : Γ(G,W)) (z : Γ(H,W)) :
    (tensorAssocLineIso F G H hF hG hH).hom.app W
      (sheafTensorSection (sheafTensor F G) H W
        (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y) ⊗ₜ[Γ(X,W)] z)) =
      sheafTensorSection F (sheafTensor G H) W
        (x ⊗ₜ[Γ(X,W)] sheafTensorSection G H W (y ⊗ₜ[Γ(X,W)] z)) := by
  let c := commonFrames F G hF hG
  let hframes := localFrames_of_locallyRankOne H hH
  let V : X → X.Opens := fun t => c.U t ⊓ (hframes t).choose
  have hV : (⨆ t, V t) = ⊤ := by
    apply top_unique
    intro t _
    exact Opens.mem_iSup.mpr ⟨t, c.mem t, (hframes t).choose_spec.1⟩
  let AF : ∀ t, ModuleTrivialOn F (V t) := fun t => (c.A t).mono inf_le_left
  let AG : ∀ t, ModuleTrivialOn G (V t) := fun t => (c.B t).mono inf_le_left
  let D : ∀ t, ModuleTrivialOn H (V t) := fun t =>
    (hframes t).choose_spec.2.some.mono inf_le_right
  let f := lineFrameIso V AF hV
  let g := lineFrameIso V AG hV
  let h := lineFrameIso V D hV
  let a := lineFrameCocycle V AF
  let b := lineFrameCocycle V AG
  let d := lineFrameCocycle V D
  let ab := productChartCocycle a b
  let bd := productChartCocycle b d
  let abd := productChartCocycle ab d
  let left : sheafTensor (sheafTensor F G) H ≅ chartModule V abd :=
    sheafTensorIso (sheafTensorIso f.symm g.symm ≪≫
      chartTensorIso (g'' := ab) (fun _ _ => rfl) hV) h.symm ≪≫
      chartTensorIso (g'' := abd) (fun _ _ => rfl) hV
  let right : sheafTensor F (sheafTensor G H) ≅ chartModule V abd :=
    sheafTensorIso f.symm (sheafTensorIso g.symm h.symm ≪≫
      chartTensorIso (g'' := bd) (fun _ _ => rfl) hV) ≪≫
      chartTensorIso (g'' := abd) (fun i j => by
        change (a.transition i j * b.transition i j) * d.transition i j =
          a.transition i j * (b.transition i j * d.transition i j)
        exact mul_assoc _ _ _) hV
  have hWV' : W ≤ V t := hWV
  let l := sheafTensorSection (sheafTensor F G) H W
    (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y) ⊗ₜ[Γ(X,W)] z)
  let r := sheafTensorSection F (sheafTensor G H) W
    (x ⊗ₜ[Γ(X,W)] sheafTensorSection G H W (y ⊗ₜ[Γ(X,W)] z))
  have hleft : chartSections abd t hWV' (left.hom.app W l) =
      ((AF t).e W hWV' x * (AG t).e W hWV' y) * (D t).e W hWV' z := by
    change chartSections abd t hWV'
      ((chartTensorIso (g'' := abd) (fun _ _ => rfl) hV).hom.app W
        ((sheafTensorMap (tensorLineFrameIso V AF AG hV).hom h.inv).app W
          (sheafTensorSection (sheafTensor F G) H W
            (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y) ⊗ₜ[Γ(X,W)] z)))) = _
    rw [sheafTensorSection_map, chartTensorIso_section]
    simp only [chartSections_apply, chartSecMul_apply, map_mul]
    change tensorLineCoordinate V AF AG hV t W hWV'
      (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y)) *
        chartSections d t hWV' ((lineFrameIso V D hV).inv.app W z) = _
    rw [tensorLineCoordinate_tmul, ArithCoh.RelativeCanonical.lineFrameIso_inv_coordinates]
  have hright : chartSections abd t hWV' (right.hom.app W r) =
      (AF t).e W hWV' x * ((AG t).e W hWV' y * (D t).e W hWV' z) := by
    change chartSections abd t hWV'
      ((chartTensorIso (g'' := abd) (g := a) (g' := bd)
        (fun i j => mul_assoc _ _ _) hV).hom.app W
        ((sheafTensorMap f.inv (tensorLineFrameIso V AG D hV).hom).app W
          (sheafTensorSection F (sheafTensor G H) W
            (x ⊗ₜ[Γ(X,W)] sheafTensorSection G H W (y ⊗ₜ[Γ(X,W)] z))))) = _
    rw [sheafTensorSection_map, chartTensorIso_section]
    simp only [chartSections_apply, chartSecMul_apply, map_mul]
    change chartSections a t hWV' ((lineFrameIso V AF hV).inv.app W x) *
      tensorLineCoordinate V AG D hV t W hWV'
        (sheafTensorSection G H W (y ⊗ₜ[Γ(X,W)] z)) = _
    rw [tensorLineCoordinate_tmul, ArithCoh.RelativeCanonical.lineFrameIso_inv_coordinates]
  have hAssoc :
      (ArithCoh.DRR.HorizontalIteration.tensorAssocLineIso
        F G H hF hG hH).inv.app W r = l := by
    change left.inv.app W (right.hom.app W r) = l
    apply (((SheafOfModules.evaluation X.ringCatSheaf (op W)).mapIso left).toLinearEquiv).injective
    change left.hom.app W (left.inv.app W (right.hom.app W r)) = left.hom.app W l
    have hid := congrArg (fun k : chartModule V abd ⟶ chartModule V abd =>
      k.app W (right.hom.app W r)) left.inv_hom_id
    change left.hom.app W (left.inv.app W (right.hom.app W r)) = right.hom.app W r at hid
    rw [hid]
    apply (chartSections abd t hWV').injective
    rw [hleft, hright, mul_assoc]
  apply (ConcreteCategory.bijective_of_isIso
    ((tensorAssocLineIso F G H hF hG hH).inv.app W)).1
  change (tensorAssocLineIso F G H hF hG hH).inv.app W
    ((tensorAssocLineIso F G H hF hG hH).hom.app W l) =
      (tensorAssocLineIso F G H hF hG hH).inv.app W r
  rw [hAssoc]
  exact congrArg (fun k => k.app W l)
    (tensorAssocLineIso F G H hF hG hH).hom_inv_id

/-- Adjunction and the original tensor frame, with no global tensor-section
surjectivity assertion. Only the chosen covering frames are tested. -/
private theorem verticalTensorPullback_hom_ext {X Y : Scheme.{0}}
    (f : Y ⟶ X) (F G : X.Modules) {ι : Type} (U : ι → X.Opens)
    (A : ∀ i, ModuleTrivialOn F (U i)) (B : ∀ i, ModuleTrivialOn G (U i))
    (hU : (⨆ i, U i) = ⊤) (M : Y.Modules)
    (a b : (Scheme.Modules.pullback f).obj (sheafTensor F G) ⟶ M)
    (h : ∀ i (x : Γ(F,U i)) (y : Γ(G,U i)),
      a.app (f ⁻¹ᵁ U i)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (sheafTensor F G)).app
          (U i) (sheafTensorSection F G (U i) (x ⊗ₜ[Γ(X,U i)] y))) =
      b.app (f ⁻¹ᵁ U i)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (sheafTensor F G)).app
          (U i) (sheafTensorSection F G (U i) (x ⊗ₜ[Γ(X,U i)] y)))) : a = b := by
  let E := tensorLineFrameIso U A B hU
  let g := productChartCocycle (lineFrameCocycle U A) (lineFrameCocycle U B)
  let adj := Scheme.Modules.pullbackPushforwardAdjunction f
  apply (adj.homEquiv (sheafTensor F G) M).injective
  apply (cancel_epi E.inv).1
  refine chartModule_hom_ext g hU ?_
  intro i
  let x := ((A i).e (U i) le_rfl).symm 1
  let y := ((B i).e (U i) le_rfl).symm 1
  have he : E.inv.app (U i) (chartUnitFrame g i) =
      sheafTensorSection F G (U i) (x ⊗ₜ[Γ(X,U i)] y) := by
    apply (tensorLineCoordinate U A B hU i (U i) le_rfl).injective
    change chartSections g i le_rfl
      (E.hom.app (U i) (E.inv.app (U i) (chartUnitFrame g i))) = _
    rw [show E.hom.app (U i) (E.inv.app (U i) (chartUnitFrame g i)) =
      chartUnitFrame g i from congrArg (fun k => k.app (U i) (chartUnitFrame g i)) E.inv_hom_id]
    rw [tensorLineCoordinate_tmul]
    simp only [x, y, chartUnitFrame, LinearEquiv.apply_symm_apply, mul_one]
  simp only [Adjunction.homEquiv_unit]
  change a.app (f ⁻¹ᵁ U i) ((adj.unit.app (sheafTensor F G)).app (U i)
    (E.inv.app (U i) (chartUnitFrame g i))) =
      b.app (f ⁻¹ᵁ U i) ((adj.unit.app (sheafTensor F G)).app (U i)
        (E.inv.app (U i) (chartUnitFrame g i)))
  rw [he]
  exact h i x y

/-- The literal removal map used at every vertical power node. -/
def verticalTensorUnitTail {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F G : X.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (eF : (Scheme.Modules.pullback f).obj F ≅ SheafOfModules.unit Y.ringCatSheaf) :
    (Scheme.Modules.pullback f).obj (sheafTensor F G) ≅
      (Scheme.Modules.pullback f).obj G :=
  let c := commonFrames F G hF hG
  originalTensorPullbackIso f c.U c.A c.B c.iSup_eq_top ≪≫
    sheafTensorIso eF (Iso.refl _) ≪≫ sheafTensorLeftUnitIso _

private theorem verticalTensorUnitTail_section {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F G : X.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (eF : (Scheme.Modules.pullback f).obj F ≅ SheafOfModules.unit Y.ringCatSheaf)
    (i : X) (W : X.Opens) (hW : W ≤ (commonFrames F G hF hG).U i)
    (x : Γ(F,W)) (y : Γ(G,W)) :
    (verticalTensorUnitTail f F G hF hG eF).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app (sheafTensor F G)).app W
        (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y))) =
      (show Γ(Y,f ⁻¹ᵁ W) from eF.hom.app (f ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app W x)) •
      (show Γ((Scheme.Modules.pullback f).obj G, f ⁻¹ᵁ W) from
        ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G).app W y) := by
  rw [show verticalTensorUnitTail f F G hF hG eF =
      originalTensorPullbackIso f (commonFrames F G hF hG).U (commonFrames F G hF hG).A
        (commonFrames F G hF hG).B (commonFrames F G hF hG).iSup_eq_top ≪≫
      sheafTensorIso eF (Iso.refl _) ≪≫ sheafTensorLeftUnitIso _ from rfl]
  rw [Iso.trans_hom, Iso.trans_hom, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    originalTensorPullbackIso_unit_tmul f _ _ _ _ i W hW]
  rw [show (sheafTensorIso eF (Iso.refl ((Scheme.Modules.pullback f).obj G))).hom =
      sheafTensorMap eF.hom (𝟙 _) from rfl, sheafTensorSection_map, leftUnit_section]
  rfl

/-- Naturality of the original left unit, checked on the original tensor
presheaf unit. This cancels the fixed suffix fold, not a chosen scalar. -/
private theorem verticalLeftUnit_naturality {X : Scheme.{0}} {F G : X.Modules}
    (a : F ⟶ G) :
    sheafTensorMap (𝟙 (SheafOfModules.unit X.ringCatSheaf)) a ≫
      (sheafTensorLeftUnitIso G).hom = (sheafTensorLeftUnitIso F).hom ≫ a := by
  apply sheafTensorSection_hom_ext
  intro W r x
  change (sheafTensorLeftUnitIso G).hom.app W
    ((sheafTensorMap (𝟙 _) a).app W (sheafTensorSection _ F W (r ⊗ₜ[Γ(X,W)] x))) =
      a.app W ((sheafTensorLeftUnitIso F).hom.app W
        (sheafTensorSection _ F W (r ⊗ₜ[Γ(X,W)] x)))
  rw [sheafTensorSection_map, leftUnit_section, leftUnit_section, Scheme.Modules.Hom.app_smul]
  rfl

private theorem verticalTensorUnit_product {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F G : X.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (eF : (Scheme.Modules.pullback f).obj F ≅ SheafOfModules.unit Y.ringCatSheaf)
    (eG : (Scheme.Modules.pullback f).obj G ≅ SheafOfModules.unit Y.ringCatSheaf) :
    (let c := commonFrames F G hF hG
     originalTensorPullbackIso f c.U c.A c.B c.iSup_eq_top ≪≫
       sheafTensorIso eF eG ≪≫ sheafTensorLeftUnitIso _) =
      verticalTensorUnitTail f F G hF hG eF ≪≫ eG := by
  let Q := originalTensorPullbackIso f (commonFrames F G hF hG).U (commonFrames F G hF hG).A
    (commonFrames F G hF hG).B (commonFrames F G hF hG).iSup_eq_top
  apply Iso.ext
  change Q.hom ≫ sheafTensorMap eF.hom eG.hom ≫
      (sheafTensorLeftUnitIso (SheafOfModules.unit Y.ringCatSheaf)).hom =
    (Q.hom ≫ sheafTensorMap eF.hom (𝟙 _) ≫
      (sheafTensorLeftUnitIso ((Scheme.Modules.pullback f).obj G)).hom) ≫ eG.hom
  rw [show sheafTensorMap eF.hom eG.hom =
    sheafTensorMap eF.hom (𝟙 _) ≫ sheafTensorMap (𝟙 _) eG.hom by
      rw [← sheafTensorMap_comp]; simp only [Category.id_comp, Category.comp_id]]
  simp only [Category.assoc]
  rw [verticalLeftUnit_naturality]

/-- Exact associator compatibility needed by one finite06 vertical successor.
The proof retains the actual common-frame maps on all four tensor nodes. -/
theorem verticalTensorUnitTail_assoc {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F G H : X.Modules) (hF : LocallyRankOne F)
    (hG : LocallyRankOne G) (hH : LocallyRankOne H)
    (eF : (Scheme.Modules.pullback f).obj F ≅ SheafOfModules.unit Y.ringCatSheaf)
    (eG : (Scheme.Modules.pullback f).obj G ≅ SheafOfModules.unit Y.ringCatSheaf) :
    verticalTensorUnitTail f (sheafTensor F G) H
      (sheafTensor_locallyRankOne F G hF hG) hH
      (verticalTensorUnitTail f F G hF hG eF ≪≫ eG) =
    (Scheme.Modules.pullback f).mapIso (tensorAssocLineIso F G H hF hG hH) ≪≫
      verticalTensorUnitTail f F (sheafTensor G H) hF
        (sheafTensor_locallyRankOne G H hG hH) eF ≪≫
      verticalTensorUnitTail f G H hG hH eG := by
  let cFG := commonFrames F G hF hG
  let cGH := commonFrames G H hG hH
  let cL := commonFrames (sheafTensor F G) H
    (sheafTensor_locallyRankOne F G hF hG) hH
  let cR := commonFrames F (sheafTensor G H) hF
    (sheafTensor_locallyRankOne G H hG hH)
  let R : X → X.Opens := fun i =>
    cFG.U i ⊓ cGH.U i ⊓ cL.U i ⊓ cR.U i ⊓ verticalAssocCover F G H hF hG hH i
  have hFG : ∀ i, R i ≤ cFG.U i := fun i =>
    inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))
  have hGH : ∀ i, R i ≤ cGH.U i := fun i =>
    inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))
  have hL : ∀ i, R i ≤ cL.U i := fun i => inf_le_left.trans (inf_le_left.trans inf_le_right)
  have hR' : ∀ i, R i ≤ cR.U i := fun i => inf_le_left.trans inf_le_right
  have hAs : ∀ i, R i ≤ verticalAssocCover F G H hF hG hH i := fun _ => inf_le_right
  have hR : (⨆ i, R i) = ⊤ := by
    apply top_unique
    intro i _
    exact Opens.mem_iSup.mpr ⟨i, ⟨⟨⟨⟨cFG.mem i, cGH.mem i⟩, cL.mem i⟩, cR.mem i⟩,
      ⟨cFG.mem i, (localFrames_of_locallyRankOne H hH i).choose_spec.1⟩⟩⟩
  apply Iso.ext
  apply verticalTensorPullback_hom_ext f (sheafTensor F G) H R
    (fun i => (cL.A i).mono (hL i)) (fun i => (cL.B i).mono (hL i)) hR _
  intro i t z
  obtain ⟨t, rfl⟩ := sheafTensorSection_surjective_on_frame
    cFG.U cFG.A cFG.B cFG.iSup_eq_top i (R i) (hFG i) t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero, TensorProduct.zero_tmul]
  | add a b ha hb => simpa only [map_add, TensorProduct.add_tmul] using congrArg₂ (· + ·) ha hb
  | tmul x y =>
    let η := (Scheme.Modules.pullbackPushforwardAdjunction f).unit
    let l := sheafTensorSection (sheafTensor F G) H (R i)
      (sheafTensorSection F G (R i) (x ⊗ₜ[Γ(X,R i)] y) ⊗ₜ[Γ(X,R i)] z)
    change (verticalTensorUnitTail f (sheafTensor F G) H _ _
      (verticalTensorUnitTail f F G hF hG eF ≪≫ eG)).hom.app _
      ((η.app (sheafTensor (sheafTensor F G) H)).app (R i) l) =
      (verticalTensorUnitTail f G H hG hH eG).hom.app _
        ((verticalTensorUnitTail f F (sheafTensor G H) _ _ eF).hom.app _
          (((Scheme.Modules.pullback f).map (tensorAssocLineIso F G H hF hG hH).hom).app _
            ((η.app (sheafTensor (sheafTensor F G) H)).app (R i) l)))
    rw [verticalTensorUnitTail_section f (sheafTensor F G) H _ _ _ i (R i) (hL i),
      pullbackUnit_naturality, verticalAssoc_section F G H hF hG hH i (R i) (hAs i),
      verticalTensorUnitTail_section f F (sheafTensor G H) _ _ _ i (R i) (hR' i),
      Scheme.Modules.Hom.app_smul,
      verticalTensorUnitTail_section f G H hG hH eG i (R i) (hGH i)]
    change (show Γ(Y,f ⁻¹ᵁ R i) from eG.hom.app _
      ((verticalTensorUnitTail f F G hF hG eF).hom.app _
        ((η.app (sheafTensor F G)).app _ (sheafTensorSection F G _ (x ⊗ₜ[Γ(X,R i)] y))))) • _ = _
    rw [verticalTensorUnitTail_section f F G hF hG eF i (R i) (hFG i),
      Scheme.Modules.Hom.app_smul]
    exact mul_smul _ _ _

private theorem verticalPullbackUnit_section {X Y : Scheme.{0}} (f : Y ⟶ X)
    (W : X.Opens) (r : Γ(X,W)) :
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit X.ringCatSheaf)).app W r) = f.app W r := by
  have h : (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      (SheafOfModules.unit X.ringCatSheaf) ≫
      (Scheme.Modules.pushforward f).map (pullbackUnitIso f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
    change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      (pullbackUnitIso f).hom = _
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
  exact congrArg (fun q => q.app W r) h

/-- Zero-power removal is the pullback of the SAME arithmetic left unit. -/
theorem verticalTensorUnitTail_unit {X Y : Scheme.{0}} (f : Y ⟶ X)
    (H : X.Modules) (hH : LocallyRankOne H) :
    verticalTensorUnitTail f (SheafOfModules.unit X.ringCatSheaf) H
      (locallyRankOne_unit X) hH (pullbackUnitIso f) =
      (Scheme.Modules.pullback f).mapIso (sheafTensorLeftUnitIso H) := by
  let O := SheafOfModules.unit X.ringCatSheaf
  let c := commonFrames O H (locallyRankOne_unit X) hH
  apply Iso.ext
  apply verticalTensorPullback_hom_ext f O H c.U c.A c.B c.iSup_eq_top _
  intro i r x
  rw [verticalTensorUnitTail_section f O H _ _ _ i (c.U i) le_rfl,
    verticalPullbackUnit_section, Functor.mapIso_hom, pullbackUnit_naturality, leftUnit_section]
  exact (Scheme.Modules.Hom.app_smul
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app H) r x).symm

/-- The intervening complex suffix fold cancels by actual tensor functoriality
and left-unit naturality. No scalar/unit ambiguity survives this equality. -/
private theorem verticalTensorUnitTail_suffix {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F G : X.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (eF : (Scheme.Modules.pullback f).obj F ≅ SheafOfModules.unit Y.ringCatSheaf)
    (T : Y.Modules) (eG : (Scheme.Modules.pullback f).obj G ≅ T) :
    (let c := commonFrames F G hF hG
     originalTensorPullbackIso f c.U c.A c.B c.iSup_eq_top ≪≫
       sheafTensorIso (Iso.refl _) eG ≪≫
       sheafTensorIso eF (Iso.refl _) ≪≫ sheafTensorLeftUnitIso _ ≪≫ eG.symm) =
      verticalTensorUnitTail f F G hF hG eF := by
  let c := commonFrames F G hF hG
  let Q := originalTensorPullbackIso f c.U c.A c.B c.iSup_eq_top
  have ht : sheafTensorMap (𝟙 _) eG.hom ≫ sheafTensorMap eF.hom (𝟙 _) =
      sheafTensorMap eF.hom (𝟙 _) ≫ sheafTensorMap (𝟙 _) eG.hom := by
    rw [← sheafTensorMap_comp, ← sheafTensorMap_comp]
    simp only [Category.id_comp, Category.comp_id]
  apply Iso.ext
  change Q.hom ≫ sheafTensorMap (𝟙 _) eG.hom ≫ sheafTensorMap eF.hom (𝟙 _) ≫
      (sheafTensorLeftUnitIso T).hom ≫ eG.inv =
    Q.hom ≫ sheafTensorMap eF.hom (𝟙 _) ≫
      (sheafTensorLeftUnitIso ((Scheme.Modules.pullback f).obj G)).hom
  calc
    _ = Q.hom ≫ (sheafTensorMap (𝟙 _) eG.hom ≫ sheafTensorMap eF.hom (𝟙 _)) ≫
        (sheafTensorLeftUnitIso T).hom ≫ eG.inv := by simp only [Category.assoc]
    _ = Q.hom ≫ (sheafTensorMap eF.hom (𝟙 _) ≫ sheafTensorMap (𝟙 _) eG.hom) ≫
        (sheafTensorLeftUnitIso T).hom ≫ eG.inv := by rw [ht]
    _ = Q.hom ≫ sheafTensorMap eF.hom (𝟙 _) ≫
        (sheafTensorMap (𝟙 _) eG.hom ≫ (sheafTensorLeftUnitIso T).hom) ≫ eG.inv := by
      simp only [Category.assoc]
    _ = _ := by
      rw [verticalLeftUnit_naturality]
      simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

local macro "coherenceLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "coherenceFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "coherenceUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalComplexUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "coherenceHead%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalFoldHead
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "coherenceFold%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualComplexFold
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

section ActualPower
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (coherenceLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (σ : K →+* ℂ) (N : C.X.Modules) (hN : LocallyRankOne N)
local notation "PB" => Scheme.Modules.pullback (complexFibreι C σ)

/-- Exact one-factor positive/negative vertical unit map. -/
def actualRRVerticalSignedFactorComplexUnitIso (positive : Bool) :
    (PB).obj (if positive then (coherenceLines% actualRRPrimePositive) C hregular hdim p
      else (coherenceLines% actualRRPrimeNegative) C p) ≅
      SheafOfModules.unit (complexFibre C σ).ringCatSheaf := by
  cases positive
  · exact (coherenceUnit% actualRRVerticalComplexUnitIso) C p hp σ
  · exact (coherenceFactors% actualRRVerticalPositiveComplexUnitIso) C hregular hdim p hp σ

/-- The fixed signed factor acting on the exact suffix, with no assigned norm. -/
def actualRRVerticalSignedFactorTailIso (positive : Bool) :
    (PB).obj (sheafTensor
      (if positive then (coherenceLines% actualRRPrimePositive) C hregular hdim p
        else (coherenceLines% actualRRPrimeNegative) C p) N) ≅ (PB).obj N :=
  verticalTensorUnitTail (complexFibreι C σ) _ N
    (by cases positive
        · exact (coherenceLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
        · exact (coherenceLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p)
    hN (actualRRVerticalSignedFactorComplexUnitIso C hregular hdim p hp σ positive)

/-- The exact removal of the chosen original power against its same suffix. -/
def actualRRVerticalPowerTailComplexIso (positive : Bool) (n : ℕ) :
    (PB).obj (sheafTensor ((coherenceLines% actualRRPrimePower) C hregular hdim p positive n) N) ≅
      (PB).obj N :=
  verticalTensorUnitTail (complexFibreι C σ) _ N
    ((coherenceLines% actualRRPrimePower_locallyRankOne) C hregular hdim p positive n) hN
    ((coherenceFactors% actualRRVerticalPrimePowerComplexUnitIso)
      C hregular hdim p hp σ positive n)

/-- The zero node agrees with the arithmetic unit in the original recursion. -/
theorem actualRRVerticalPowerTailComplexIso_zero (positive : Bool) :
    actualRRVerticalPowerTailComplexIso C hregular hdim p hp σ N hN positive 0 =
      (PB).mapIso (sheafTensorLeftUnitIso N) :=
  verticalTensorUnitTail_unit (complexFibreι C σ) N hN

/-- Crucial finite06 successor readback: the original whole-power unit is
exactly the original associator followed by the two actual removal maps. -/
theorem actualRRVerticalPowerTailComplexIso_succ (positive : Bool) (n : ℕ) :
    let F := if positive then (coherenceLines% actualRRPrimePositive) C hregular hdim p
      else (coherenceLines% actualRRPrimeNegative) C p
    let hF : LocallyRankOne F := by
      cases positive
      · exact (coherenceLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
      · exact (coherenceLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
    let G := (coherenceLines% actualRRPrimePower) C hregular hdim p positive n
    let hG := (coherenceLines% actualRRPrimePower_locallyRankOne) C hregular hdim p positive n
    actualRRVerticalPowerTailComplexIso C hregular hdim p hp σ N hN positive (n+1) =
      (PB).mapIso (tensorAssocLineIso F G N hF hG hN) ≪≫
      actualRRVerticalSignedFactorTailIso C hregular hdim p hp σ (sheafTensor G N)
        (sheafTensor_locallyRankOne G N hG hN) positive ≪≫
      actualRRVerticalPowerTailComplexIso C hregular hdim p hp σ N hN positive n := by
  intro F hF G hG
  have key : (coherenceFactors% actualRRVerticalPrimePowerComplexUnitIso)
      C hregular hdim p hp σ positive (n+1) =
      verticalTensorUnitTail (complexFibreι C σ) F G hF hG
        (actualRRVerticalSignedFactorComplexUnitIso C hregular hdim p hp σ positive) ≪≫
      (coherenceFactors% actualRRVerticalPrimePowerComplexUnitIso)
        C hregular hdim p hp σ positive n := by
    rw [← verticalTensorUnit_product]
    rw [(coherenceFactors% actualRRVerticalPrimePowerComplexUnitIso.eq_2)]
    cases positive <;> rfl
  show verticalTensorUnitTail (complexFibreι C σ) (sheafTensor F G) N
    (sheafTensor_locallyRankOne F G hF hG) hN
    ((coherenceFactors% actualRRVerticalPrimePowerComplexUnitIso)
      C hregular hdim p hp σ positive (n+1)) = _
  rw [key]
  exact verticalTensorUnitTail_assoc (complexFibreι C σ) F G N hF hG hN _ _

/-- Literal fixed-list head is this same integer-power removal, not an
independently trivialized carrier. -/
theorem actualRRVerticalConsPullbackIso_eq_power
    (d : (coherenceLines% actualRRPrime) C →₀ ℤ)
    (ps : List ((coherenceLines% actualRRPrime) C)) :
    (coherenceHead% actualRRFiniteSheafList_vertical_consPullbackIso)
      C hregular hdim σ d p hp ps =
      verticalTensorUnitTail (complexFibreι C σ)
        ((coherenceLines% actualRRIntegerPrimeSheaf) C hregular hdim p (d p))
        ((coherenceLines% actualRRFiniteSheafList) C hregular hdim d ps)
        ((coherenceLines% actualRRIntegerPrimeSheaf_locallyRankOne) C hregular hdim p (d p))
        ((coherenceLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps)
        ((coherenceFactors% actualRRVerticalIntegerPrimeComplexUnitIso)
          C hregular hdim p hp σ (d p)) := by
  rw [(coherenceHead% actualRRFiniteSheafList_vertical_consPullbackIso.eq_1),
    (coherenceHead% actualRRComplexFiniteSheafList_vertical_consIso.eq_1),
    (coherenceFold% actualRRFiniteSheafList_complexPullbackIso.eq_2)]
  rw [← verticalTensorUnitTail_suffix (complexFibreι C σ) _ _ _ _ _ _
    ((coherenceFold% actualRRFiniteSheafList_complexPullbackIso) C hregular hdim σ d ps)]
  simp only [Iso.trans_assoc]
end ActualPower

private theorem verticalTensorUnitTail_arithmeticIso {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F G H : X.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (hH : LocallyRankOne H) (a : F ≅ G)
    (eG : (Scheme.Modules.pullback f).obj G ≅ SheafOfModules.unit Y.ringCatSheaf) :
    verticalTensorUnitTail f F H hF hH ((Scheme.Modules.pullback f).mapIso a ≪≫ eG) =
      (Scheme.Modules.pullback f).mapIso (sheafTensorIso a (Iso.refl H)) ≪≫
        verticalTensorUnitTail f G H hG hH eG := by
  let cF := commonFrames F H hF hH
  let cG := commonFrames G H hG hH
  let U : X → X.Opens := fun i => cF.U i ⊓ cG.U i
  have hU : (⨆ i, U i) = ⊤ :=
    top_unique fun i _ => Opens.mem_iSup.mpr ⟨i, cF.mem i, cG.mem i⟩
  apply Iso.ext
  apply verticalTensorPullback_hom_ext f F H U
    (fun i => (cF.A i).mono inf_le_left) (fun i => (cF.B i).mono inf_le_left) hU _
  intro i x y
  change (verticalTensorUnitTail f F H hF hH _).hom.app _ _ =
    (verticalTensorUnitTail f G H hG hH eG).hom.app _
      (((Scheme.Modules.pullback f).map (sheafTensorMap a.hom (𝟙 H))).app _ _)
  rw [verticalTensorUnitTail_section f F H _ _ _ i (U i) inf_le_left,
    pullbackUnit_naturality, sheafTensorSection_map,
    verticalTensorUnitTail_section f G H _ _ _ i (U i) inf_le_right]
  change (show Γ(Y,f ⁻¹ᵁ U i) from eG.hom.app _
    (((Scheme.Modules.pullback f).map a.hom).app _ _)) • _ = _
  rw [pullbackUnit_naturality]
  rfl

theorem verticalComm_section {X : Scheme.{0}}
    (F G : X.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (i : X) (W : X.Opens) (hW : W ≤ (commonFrames F G hF hG).U i)
    (x : Γ(F,W)) (y : Γ(G,W)) :
    (tensorCommLineIso F G hF hG).hom.app W
      (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y)) =
      sheafTensorSection G F W (y ⊗ₜ[Γ(X,W)] x) := by
  let c := commonFrames F G hF hG
  let f := lineFrameIso c.U c.A c.iSup_eq_top
  let g := lineFrameIso c.U c.B c.iSup_eq_top
  let p := productChartCocycle c.cocF c.cocG
  let L := tensorLineFrameIso c.U c.A c.B c.iSup_eq_top
  let R : sheafTensor G F ≅ chartModule c.U p :=
    sheafTensorIso g.symm f.symm ≪≫
      chartTensorIso (g'' := p) (g := c.cocG) (g' := c.cocF)
        (fun _ _ => mul_comm _ _) c.iSup_eq_top
  apply (ConcreteCategory.bijective_of_isIso (R.hom.app W)).1
  change R.hom.app W (R.inv.app W (L.hom.app W
    (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y)))) = _
  rw [show R.hom.app W (R.inv.app W (L.hom.app W
    (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y)))) =
    L.hom.app W (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y)) from
      congrArg (fun k : chartModule c.U p ⟶ chartModule c.U p => k.app W
        (L.hom.app W (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y)))) R.inv_hom_id]
  apply (chartSections p i hW).injective
  change tensorLineCoordinate c.U c.A c.B c.iSup_eq_top i W hW
    (sheafTensorSection F G W (x ⊗ₜ[Γ(X,W)] y)) = _
  rw [tensorLineCoordinate_tmul]
  change _ = chartSections p i hW
    ((chartTensorIso (g'' := p) (g := c.cocG) (g' := c.cocF)
      (fun _ _ => mul_comm _ _) c.iSup_eq_top).hom.app W
      ((sheafTensorMap g.inv f.inv).app W
        (sheafTensorSection G F W (y ⊗ₜ[Γ(X,W)] x))))
  rw [sheafTensorSection_map, chartTensorIso_section]
  simp only [chartSections_apply, chartSecMul_apply, map_mul]
  change _ = chartSections c.cocG i hW (g.inv.app W y) *
    chartSections c.cocF i hW (f.inv.app W x)
  rw [ArithCoh.RelativeCanonical.lineFrameIso_inv_coordinates,
    ArithCoh.RelativeCanonical.lineFrameIso_inv_coordinates, mul_comm]

private theorem verticalTensorUnit_commProduct {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F G : X.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (eF : (Scheme.Modules.pullback f).obj F ≅ SheafOfModules.unit Y.ringCatSheaf)
    (eG : (Scheme.Modules.pullback f).obj G ≅ SheafOfModules.unit Y.ringCatSheaf) :
    (Scheme.Modules.pullback f).mapIso (tensorCommLineIso F G hF hG) ≪≫
        verticalTensorUnitTail f G F hG hF eG ≪≫ eF =
      verticalTensorUnitTail f F G hF hG eF ≪≫ eG := by
  let c := commonFrames F G hF hG
  let d := commonFrames G F hG hF
  let U : X → X.Opens := fun i => c.U i ⊓ d.U i
  have hU : (⨆ i, U i) = ⊤ :=
    top_unique fun i _ => Opens.mem_iSup.mpr ⟨i, c.mem i, d.mem i⟩
  apply Iso.ext
  apply verticalTensorPullback_hom_ext f F G U
    (fun i => (c.A i).mono inf_le_left) (fun i => (c.B i).mono inf_le_left) hU _
  intro i x y
  change eF.hom.app _ ((verticalTensorUnitTail f G F hG hF eG).hom.app _
    (((Scheme.Modules.pullback f).map (tensorCommLineIso F G hF hG).hom).app _ _)) =
      eG.hom.app _ ((verticalTensorUnitTail f F G hF hG eF).hom.app _ _)
  rw [pullbackUnit_naturality, verticalComm_section F G hF hG i (U i) inf_le_left,
    verticalTensorUnitTail_section f G F hG hF eG i (U i) inf_le_right,
    verticalTensorUnitTail_section f F G hF hG eF i (U i) inf_le_left,
    Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
  exact mul_comm (G := Γ(Y, f ⁻¹ᵁ U i)) _ _

section ActualCancellation
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (coherenceLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
local notation "I" => (coherenceLines% actualRRPrimeNegative) C p
local notation "P" => (coherenceLines% actualRRPrimePositive) C hregular hdim p
local notation "hI" => (coherenceLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
local notation "hP" => (coherenceLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p

/-- Actual positive-after-negative cancellation on the fixed arithmetic line. -/
def actualRRVerticalPositiveNegativeCancellation (N : C.X.Modules) (hN : LocallyRankOne N) :
    sheafTensor P (sheafTensor I N) ≅ N :=
  (tensorAssocLineIso P I N hP hI hN).symm ≪≫
    sheafTensorIso (tensorCommLineIso P I hP hI ≪≫
      ((coherenceLines% actualRRPrimeNegativePositiveIso) C hregular hdim p)) (Iso.refl N) ≪≫
    sheafTensorLeftUnitIso N

private theorem actualRRVerticalNegativePositiveUnit (σ : K →+* ℂ) :
    (Scheme.Modules.pullback (complexFibreι C σ)).mapIso
      ((coherenceLines% actualRRPrimeNegativePositiveIso) C hregular hdim p) ≪≫
      pullbackUnitIso (complexFibreι C σ) =
    verticalTensorUnitTail (complexFibreι C σ) I P hI hP
      ((coherenceUnit% actualRRVerticalComplexUnitIso) C p hp σ) ≪≫
      ((coherenceFactors% actualRRVerticalPositiveComplexUnitIso) C hregular hdim p hp σ) := by
  let U := verticalTensorUnitTail (complexFibreι C σ) I P hI hP
    ((coherenceUnit% actualRRVerticalComplexUnitIso) C p hp σ)
  let E := (Scheme.Modules.pullback (complexFibreι C σ)).mapIso
    ((coherenceLines% actualRRPrimeNegativePositiveIso) C hregular hdim p) ≪≫
      pullbackUnitIso (complexFibreι C σ)
  change E = U ≪≫ U.symm ≪≫ E
  exact (Iso.self_symm_id_assoc U E).symm

/-- The signed inverse step uses precisely finite06's two original unit maps.
This is an equality of actual fibre sheaf maps before determinant/norm transport. -/
theorem actualRRVerticalPositiveNegativeCancellation_complex
    (σ : K →+* ℂ) (N : C.X.Modules) (hN : LocallyRankOne N) :
    (Scheme.Modules.pullback (complexFibreι C σ)).mapIso
      (actualRRVerticalPositiveNegativeCancellation C hregular hdim p N hN) =
      actualRRVerticalSignedFactorTailIso C hregular hdim p hp σ (sheafTensor I N)
        (sheafTensor_locallyRankOne I N hI hN) true ≪≫
      actualRRVerticalSignedFactorTailIso C hregular hdim p hp σ N hN false := by
  let f := complexFibreι C σ
  let PB := Scheme.Modules.pullback f
  let eI := (coherenceUnit% actualRRVerticalComplexUnitIso) C p hp σ
  let eP := (coherenceFactors% actualRRVerticalPositiveComplexUnitIso) C hregular hdim p hp σ
  let E := tensorCommLineIso P I hP hI ≪≫
    ((coherenceLines% actualRRPrimeNegativePositiveIso) C hregular hdim p)
  have he : (PB).mapIso E ≪≫ pullbackUnitIso f =
      verticalTensorUnitTail f P I hP hI eP ≪≫ eI := by
    rw [show (PB).mapIso E = (PB).mapIso (tensorCommLineIso P I hP hI) ≪≫
      (PB).mapIso ((coherenceLines% actualRRPrimeNegativePositiveIso) C hregular hdim p) from
        (PB).mapIso_trans _ _]
    rw [Iso.trans_assoc, actualRRVerticalNegativePositiveUnit C hregular hdim p hp σ]
    exact verticalTensorUnit_commProduct f P I hP hI eP eI
  have ha := verticalTensorUnitTail_assoc f P I N hP hI hN eP eI
  rw [← he, verticalTensorUnitTail_arithmeticIso f (sheafTensor P I)
    (SheafOfModules.unit C.X.ringCatSheaf) N _ (locallyRankOne_unit _) hN E,
    verticalTensorUnitTail_unit] at ha
  apply Iso.ext
  apply (cancel_epi ((PB).mapIso (tensorAssocLineIso P I N hP hI hN)).hom).1
  have hh := congrArg Iso.hom ha
  let a := tensorAssocLineIso P I N hP hI hN
  have hc : (PB).map a.hom ≫ (PB).map a.inv = 𝟙 _ := by
    rw [← (PB).map_comp, a.hom_inv_id, (PB).map_id]
  simp only [actualRRVerticalPositiveNegativeCancellation, Functor.mapIso_hom,
    Iso.trans_hom, Iso.symm_hom, Functor.map_comp]
  change (PB).map a.hom ≫
    ((PB).map a.inv ≫ (PB).map (sheafTensorIso E (Iso.refl N)).hom ≫
      (PB).map (sheafTensorLeftUnitIso N).hom) = _
  rw [← Category.assoc, hc, Category.id_comp]
  exact hh

end ActualCancellation
end ArithCoh.Faltings.RiemannRochConstruction
