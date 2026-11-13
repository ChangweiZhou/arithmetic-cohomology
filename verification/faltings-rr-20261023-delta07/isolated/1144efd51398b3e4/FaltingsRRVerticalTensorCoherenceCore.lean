import RequestProject.Faltings.Calculus.OriginalVerticalComponentPositiveSections
import FaltingsRRVerticalFixedPositiveHead
import FaltingsRRActualVerticalFoldHead
import RequestProject.DRR.HorizontalIteration.TensorCancellation
import RequestProject.Archimedean.RankOneTildeTensorNormalization

/-! The exact monoidal comparison required by the
fixed finite06 vertical prime-power fold. The local multiplication below is
the existing tensorAssocLineIso chart body, not a supplied coherence/isometry.
No alternative norm or divisor presentation is introduced. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.DRR.HorizontalIteration ArithCoh.Archimedean
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.RankOneTildeTensorComparison
open scoped Classical TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.verticalAssocCover"
  err.flush : IO Unit)


def verticalAssocCover {X : Scheme.{0}}
    (F G H : X.Modules) (hF : LocallyRankOne F)
    (hG : LocallyRankOne G) (hH : LocallyRankOne H) (t : X) : X.Opens :=
  (commonFrames F G hF hG).U t ⊓ (localFrames_of_locallyRankOne H hH t).choose

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.verticalAssoc_section"
  err.flush : IO Unit)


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
    rw [tensorLineCoordinate_tmul, lineFrameIso_inv_coordinates]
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
    rw [tensorLineCoordinate_tmul, lineFrameIso_inv_coordinates]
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

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.verticalTensorPullback_hom_ext"
  err.flush : IO Unit)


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

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.verticalTensorUnitTail"
  err.flush : IO Unit)


/-- The literal removal map used at every vertical power node. -/
def verticalTensorUnitTail {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F G : X.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (eF : (Scheme.Modules.pullback f).obj F ≅ SheafOfModules.unit Y.ringCatSheaf) :
    (Scheme.Modules.pullback f).obj (sheafTensor F G) ≅
      (Scheme.Modules.pullback f).obj G :=
  let c := commonFrames F G hF hG
  originalTensorPullbackIso f c.U c.A c.B c.iSup_eq_top ≪≫
    sheafTensorIso eF (Iso.refl _) ≪≫ sheafTensorLeftUnitIso _

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.verticalTensorUnitTail_section"
  err.flush : IO Unit)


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
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app G).app W y)) := by
  let c := commonFrames F G hF hG
  change (sheafTensorLeftUnitIso _).hom.app _
    ((sheafTensorMap eF.hom (𝟙 _)).app _
      ((originalTensorPullbackIso f c.U c.A c.B c.iSup_eq_top).hom.app _ _)) = _
  rw [originalTensorPullbackIso_unit_tmul f c.U c.A c.B c.iSup_eq_top i W hW,
    sheafTensorSection_map, leftUnit_section] <;> rfl

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.verticalLeftUnit_naturality"
  err.flush : IO Unit)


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

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.verticalTensorUnit_product"
  err.flush : IO Unit)


private theorem verticalTensorUnit_product {X Y : Scheme.{0}} (f : Y ⟶ X)
    (F G : X.Modules) (hF : LocallyRankOne F) (hG : LocallyRankOne G)
    (eF : (Scheme.Modules.pullback f).obj F ≅ SheafOfModules.unit Y.ringCatSheaf)
    (eG : (Scheme.Modules.pullback f).obj G ≅ SheafOfModules.unit Y.ringCatSheaf) :
    (let c := commonFrames F G hF hG
     originalTensorPullbackIso f c.U c.A c.B c.iSup_eq_top ≪≫
       sheafTensorIso eF eG ≪≫ sheafTensorLeftUnitIso _) =
      verticalTensorUnitTail f F G hF hG eF ≪≫ eG := by
  apply Iso.ext
  dsimp [verticalTensorUnitTail, sheafTensorIso]
  rw [show sheafTensorMap eF.hom eG.hom =
    sheafTensorMap eF.hom (𝟙 _) ≫ sheafTensorMap (𝟙 _) eG.hom by
      rw [← sheafTensorMap_comp]; simp]
  let c := commonFrames F G hF hG
  simpa only [Category.assoc] using
    congrArg
      (fun k : sheafTensor (SheafOfModules.unit Y.ringCatSheaf)
          ((Scheme.Modules.pullback f).obj G) ⟶ SheafOfModules.unit Y.ringCatSheaf =>
        (originalTensorPullbackIso f c.U c.A c.B c.iSup_eq_top).hom ≫
          sheafTensorMap eF.hom (𝟙 _) ≫ k)
      (verticalLeftUnit_naturality eG.hom)

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.verticalTensorUnitTail_assoc"
  err.flush : IO Unit)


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
  have hFG (i : X) : R i ≤ cFG.U i := by
    intro point hpoint
    exact hpoint.1.1.1.1
  have hGH (i : X) : R i ≤ cGH.U i := by
    intro point hpoint
    exact hpoint.1.1.1.2
  have hL (i : X) : R i ≤ cL.U i := by
    intro point hpoint
    exact hpoint.1.1.2
  have hR' (i : X) : R i ≤ cR.U i := by
    intro point hpoint
    exact hpoint.1.2
  have hAs (i : X) : R i ≤ verticalAssocCover F G H hF hG hH i := by
    intro point hpoint
    exact hpoint.2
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

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.verticalPullbackUnit_section"
  err.flush : IO Unit)


private theorem verticalPullbackUnit_section {X Y : Scheme.{0}} (f : Y ⟶ X)
    (W : X.Opens) (r : Γ(X,W)) :
    (pullbackUnitIso f).hom.app (f ⁻¹ᵁ W)
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit X.ringCatSheaf)).app W r) = f.app W r := by
  have h := congrArg
    (fun t : SheafOfModules.unit X.ringCatSheaf ⟶
      (Scheme.Modules.pushforward f).obj (SheafOfModules.unit Y.ringCatSheaf) =>
      Scheme.Modules.Hom.app t W r)
    (SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom)
  rw [Adjunction.homEquiv_unit] at h
  exact h

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.verticalTensorUnitTail_unit"
  err.flush : IO Unit)


/-- Zero-power removal is the pullback of the SAME arithmetic left unit. -/
theorem verticalTensorUnitTail_unit {X Y : Scheme.{0}} (f : Y ⟶ X)
    (H : X.Modules) (hH : LocallyRankOne H) :
    verticalTensorUnitTail f (SheafOfModules.unit X.ringCatSheaf) H
      (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne X) hH (pullbackUnitIso f) =
      (Scheme.Modules.pullback f).mapIso (sheafTensorLeftUnitIso H) := by
  let O := SheafOfModules.unit X.ringCatSheaf
  let c := commonFrames O H (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne X) hH
  apply Iso.ext
  apply verticalTensorPullback_hom_ext f O H c.U c.A c.B c.iSup_eq_top _
  intro i r x
  simp only [Functor.mapIso_hom]
  rw [verticalTensorUnitTail_section f O H _ _ _ i (c.U i) le_rfl,
    verticalPullbackUnit_section, pullbackUnit_naturality, leftUnit_section]
  exact (Scheme.Modules.Hom.app_smul
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app H) r x).symm

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalHeadCoherence.verticalTensorUnitTail_suffix"
  err.flush : IO Unit)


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


end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let names : List Lean.Name := [
    ``ArithCoh.Faltings.RiemannRochConstruction.verticalAssocCover,
    ``ArithCoh.Faltings.RiemannRochConstruction.verticalAssoc_section,
    ``ArithCoh.Faltings.RiemannRochConstruction.verticalTensorUnitTail,
    ``ArithCoh.Faltings.RiemannRochConstruction.verticalTensorUnitTail_assoc,
    ``ArithCoh.Faltings.RiemannRochConstruction.verticalTensorUnitTail_unit,
    Lean.mkPrivateNameCore `FaltingsRRVerticalTensorCoherenceCore `ArithCoh.Faltings.RiemannRochConstruction.verticalTensorPullback_hom_ext,
    Lean.mkPrivateNameCore `FaltingsRRVerticalTensorCoherenceCore `ArithCoh.Faltings.RiemannRochConstruction.verticalTensorUnitTail_section,
    Lean.mkPrivateNameCore `FaltingsRRVerticalTensorCoherenceCore `ArithCoh.Faltings.RiemannRochConstruction.verticalLeftUnit_naturality,
    Lean.mkPrivateNameCore `FaltingsRRVerticalTensorCoherenceCore `ArithCoh.Faltings.RiemannRochConstruction.verticalTensorUnit_product,
    Lean.mkPrivateNameCore `FaltingsRRVerticalTensorCoherenceCore `ArithCoh.Faltings.RiemannRochConstruction.verticalPullbackUnit_section,
    Lean.mkPrivateNameCore `FaltingsRRVerticalTensorCoherenceCore `ArithCoh.Faltings.RiemannRochConstruction.verticalTensorUnitTail_suffix]
  for name in names do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "ORIGINAL TENSOR COHERENCE CORE COMPLETE"
