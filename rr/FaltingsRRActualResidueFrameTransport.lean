import FaltingsRRActualResidueFrameCovariance

/-! Narrow source-bound adaptation of checked Mumford b461513f2 generic
frame-generator normalization against existing Faltings CORE owners.
Immediate consumer: SAME actual original normal/PN/E-pullback coordinates
and coefficient/J covariance, then global residueH0 descent in intrinsic FRR.
All generic calculations are PRIVATE; no source owner is migrated. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
namespace ArithCoh.Faltings.RiemannRochConstruction.FrameTransport

section Free
variable {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{0})
  [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  [J.HasSheafCompose (forget₂ RingCat.{0} AddCommGrpCat.{0})]
local instance : HasFiniteBiproducts (SheafOfModules.{0} R) :=
  HasFiniteBiproducts.of_hasFiniteProducts

private theorem residueFreeInjectionProjection (n : ℕ) (b j : Fin n) :
    SheafOfModules.ιFree b ≫ freeSheafProjection R n j =
      if b = j then 𝟙 (SheafOfModules.unit R) else 0 := by
  classical
  let f := fun _ : Fin n => SheafOfModules.unit R
  change Sigma.ι f b ≫ ((biproduct.isoCoproduct f).inv ≫
    (biproduct.isoProduct f).hom) ≫ Pi.π f j = _
  simp only [biproduct.isoCoproduct_inv, biproduct.isoProduct_hom,
    Category.assoc, Pi.lift_π, Sigma.ι_desc_assoc]
  simpa using biproduct.ι_π f b j

private theorem residueFreeEvaluationGenerator (n : ℕ) (b : Fin n) (Q : Cᵒᵖ) :
    (freeSheafEvaluationIso R n Q).hom
      ((SheafOfModules.ιFree b).val.app Q (1 : R.val.obj Q)) = Pi.single b 1 := by
  classical
  funext j
  have he := ConcreteCategory.congr_hom (freeSheafEvaluationIso_projection R n Q j)
    ((SheafOfModules.ιFree b).val.app Q (1 : R.val.obj Q))
  change (freeSheafEvaluationIso R n Q).hom
      ((SheafOfModules.ιFree b).val.app Q (1 : R.val.obj Q)) j =
    (SheafOfModules.ιFree b ≫ freeSheafProjection R n j).val.app Q
      (1 : R.val.obj Q) at he
  rw [he, residueFreeInjectionProjection]
  split_ifs with hb
  · subst j
    simp
  · rw [Pi.single_eq_of_ne (Ne.symm hb)]
    rfl
end Free

variable {X : Scheme.{0}} {F : X.Modules} {U : X.Opens}
local instance (V : X.Opens) :
    HasWeakSheafify ((_root_.Opens.grothendieckTopology X).over V) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint
local instance (V : X.Opens) :
    ((_root_.Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{0} :=
  inferInstance

private theorem residueOverUnit (Q : (Over U)ᵒᵖ) :
    (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).hom.val.app Q
      (1 : U.toScheme.ringCatSheaf.val.obj
        (op (U.overEquivalence.functor.obj Q.unop))) =
      (1 : (X.ringCatSheaf.over U).val.obj Q) := by
  let E := Scheme.Modules.overEquiv U
  have hu : (E.unitIso.app (SheafOfModules.unit (X.ringCatSheaf.over U))).hom.val.app Q
      (1 : (X.ringCatSheaf.over U).val.obj Q) =
      (1 : U.toScheme.ringCatSheaf.val.obj
        (op (U.overEquivalence.functor.obj Q.unop))) := by
    change (PresheafOfModules.unit (X.ringCatSheaf.over U).val).map
      (U.overEquivalence.unitInv.app Q.unop).op
        (1 : (X.ringCatSheaf.over U).val.obj Q) =
      (1 : U.toScheme.ringCatSheaf.val.obj
        (op (U.overEquivalence.functor.obj Q.unop)))
    exact PresheafOfModules.unit_map_one (X.ringCatSheaf.over U).val
      (U.overEquivalence.unitInv.app Q.unop).op
  have hi := congrArg
    ((E.unitIso.app (SheafOfModules.unit (X.ringCatSheaf.over U))).inv.val.app Q) hu
  have hcMap := congrArg (fun k => k.val.app Q)
    (E.unitIso.app (SheafOfModules.unit (X.ringCatSheaf.over U))).hom_inv_id
  have hc := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hcMap)
    (1 : (X.ringCatSheaf.over U).val.obj Q)
  change _ = (1 : (X.ringCatSheaf.over U).val.obj Q) at hc
  change (E.unitIso.app (SheafOfModules.unit (X.ringCatSheaf.over U))).inv.val.app Q
    (1 : U.toScheme.ringCatSheaf.val.obj
      (op (U.overEquivalence.functor.obj Q.unop))) = _
  exact hi.symm.trans hc

/-- A section that is an actual free generator in the restriction frame has
its usual coordinate vector in the existing over-open frame. -/
private theorem residueRankFrameGenerator {n : ℕ}
    (t : F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (b : Fin n) (s : Γ(F, U))
    (h : t.hom.val.app (op ⊤) (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b).val.app (op ⊤) (1 : Γ(U.toScheme, ⊤))) :
    (moduleRankFrameOfRestrictionIso t).e U le_rfl s = Pi.single b 1 := by
  classical
  let E := Scheme.Modules.overEquiv U
  let Q : (Over U)ᵒᵖ := op (Over.mk (homOfLE (show U ≤ U from le_rfl)))
  let V : U.toScheme.Opens := U.overEquivalence.functor.obj Q.unop
  let g : V ⟶ ⊤ := homOfLE le_top
  let k : U.ι ''ᵁ V ⟶ U := U.ι.opensFunctor.map g ≫ eqToHom U.ι_image_top
  have hV : t.hom.val.app (op V) (F.presheaf.map k.op s) =
      (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b).val.app (op V) (1 : Γ(U.toScheme, V)) := by
    have hn := PresheafOfModules.naturality_apply t.hom.val g.op
      (F.presheaf.map (eqToHom U.ι_image_top).op s)
    rw [h] at hn
    have hi := PresheafOfModules.naturality_apply
      (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b).val g.op
      (1 : Γ(U.toScheme, ⊤))
    simp only [SheafOfModules.unit_val, PresheafOfModules.unit_map_one] at hi
    simpa only [k, op_comp, Functor.map_comp, ConcreteCategory.comp_apply] using
      hn.trans hi.symm
  let a := (E.unitIso.app (F.over U)).hom ≫
    E.inverse.map (((Scheme.Modules.overFunctorEquiv U).app F).hom ≫ t.hom)
  have ha : a.val.app Q s =
      (E.inverse.map (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b)).val.app Q
        (1 : Γ(U.toScheme, V)) := by
    change t.hom.val.app (op V)
      (F.presheaf.map (U.overEquivalence.unitInv.app Q.unop).left.op s) =
        (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b).val.app (op V) (1 : Γ(U.toScheme, V))
    have hk : (U.overEquivalence.unitInv.app Q.unop).left = k := Subsingleton.elim _ _
    rw [hk]
    exact hV
  let p := (asIso (sigmaComparison E.inverse
      (fun _ : Fin n => SheafOfModules.unit U.toScheme.ringCatSheaf))).symm ≪≫
    Sigma.mapIso (fun _ : Fin n => U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf)
  have hp : E.inverse.map (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b) ≫ p.hom =
      (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).hom ≫
        SheafOfModules.ιFree (R := X.ringCatSheaf.over U) b := by
    change E.inverse.map (Sigma.ι (fun _ : Fin n =>
        SheafOfModules.unit U.toScheme.ringCatSheaf) b) ≫
      inv (sigmaComparison E.inverse (fun _ : Fin n =>
        SheafOfModules.unit U.toScheme.ringCatSheaf)) ≫
      CategoryTheory.Limits.Sigma.map (fun _ : Fin n =>
        (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).hom) = _
    rw [map_ι_comp_inv_sigmaComparison_assoc, Sigma.ι_map]
    rfl
  have hgen : (overFreeIsoOfRestrictIso t).hom.val.app Q s =
      (SheafOfModules.ιFree (R := X.ringCatSheaf.over U) b).val.app Q
        (1 : (X.ringCatSheaf.over U).val.obj Q) := by
    change p.hom.val.app Q (a.val.app Q s) = _
    rw [ha]
    have hpMap := congrArg (fun z => z.val.app Q) hp
    have hp' := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom hpMap)
      (1 : Γ(U.toScheme, V))
    change p.hom.val.app Q
      ((E.inverse.map (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) b)).val.app Q (1 : Γ(U.toScheme, V))) =
      (SheafOfModules.ιFree (R := X.ringCatSheaf.over U) b).val.app Q
        ((U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).hom.val.app Q
          (1 : Γ(U.toScheme, V))) at hp'
    rw [residueOverUnit] at hp'
    exact hp'
  change (freeSheafEvaluationIso (X.ringCatSheaf.over U) n Q).hom
    ((overFreeIsoOfRestrictIso t).hom.val.app Q s) = _
  rw [hgen]
  exact residueFreeEvaluationGenerator (X.ringCatSheaf.over U) n b Q


private theorem residueFreeOneInverse (S : Scheme.{0}) :
    (freeOneIso S.ringCatSheaf).inv =
      SheafOfModules.ιFree (R := S.ringCatSheaf) (0 : Fin 1) := by
  let F := fun _ : Fin 1 => SheafOfModules.unit S.ringCatSheaf
  have h := IsColimit.comp_coconePointUniqueUpToIso_inv
    (colimit.isColimit (Discrete.functor F)) (colimitCoconeOfUnique F).isColimit
    (Discrete.mk (0 : Fin 1))
  change (𝟙 (SheafOfModules.unit S.ringCatSheaf)) ≫
    (freeOneIso S.ringCatSheaf).inv = SheafOfModules.ιFree (0 : Fin 1) at h
  simpa only [Category.id_comp] using h

/-- The previously proved finite-free generator normalization, specialized
to the actual rank-one restriction frame and its original unit. -/
private theorem residueLineGenerator {X : Scheme.{0}} {F : X.Modules}
    {U : X.Opens}
    (t : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (s : Γ(F, U))
    (h : t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (1 : Γ(U.toScheme, ⊤))) :
    (lineCoordinatesOfRestrictionIso t).e U le_rfl s = 1 := by
  have hf : (t ≪≫ (freeOneIso U.toScheme.ringCatSheaf).symm).hom.app ⊤
      (F.presheaf.map (eqToHom U.ι_image_top).op s) =
        (SheafOfModules.ιFree (R := U.toScheme.ringCatSheaf) (0 : Fin 1)).val.app
          (op ⊤) (1 : Γ(U.toScheme, ⊤)) := by
    change Scheme.Modules.Hom.app (X := U.toScheme)
      (freeOneIso U.toScheme.ringCatSheaf).inv ⊤
      (t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s)) = _
    rw [h, residueFreeOneInverse]
    rfl
  have hg := residueRankFrameGenerator
    (t ≪≫ (freeOneIso U.toScheme.ringCatSheaf).symm) (0 : Fin 1) s hf
  change (moduleRankFrameOfRestrictionIso
    (t ≪≫ (freeOneIso U.toScheme.ringCatSheaf).symm)).e U le_rfl s 0 = 1
  exact (congrFun hg 0).trans (Pi.single_eq_same _ _)


private theorem residueChartRestrictGenerator {Y : Scheme.{0}} {ι : Type}
    {V : ι → Y.Opens} (g : ChartCocycle V) (a : ι) :
    (chartRestrictIso g a).hom.app ⊤
        ((chartModule V g).presheaf.map (eqToHom (V a).ι_image_top).op
          ((chartSections g a le_rfl).symm 1)) =
      (1 : Γ((V a).toScheme, ⊤)) := by
  change ((V a).ι.appIso ⊤).hom
    (chartSections g a ((V a).ι_image_le ⊤)
      (chartRes (V a).ι_image_top.le ((chartSections g a le_rfl).symm 1))) = 1
  rw [chartSections_res g a (le_refl (V a)) (V a).ι_image_top.le,
    LinearEquiv.apply_symm_apply, map_one, map_one]


private theorem chartFrameCoordinates_eq {Y : Scheme.{0}} {ι : Type}
    {V : ι → Y.Opens} (g : ChartCocycle V) (i : ι)
    (W : Y.Opens) (hW : W ≤ V i) :
    (lineCoordinatesOfRestrictionIso (chartRestrictIso g i)).e W hW = chartSections g i hW := by
  let A := lineCoordinatesOfRestrictionIso (chartRestrictIso g i)
  let z := (chartSections g i le_rfl).symm (1 : Γ(Y,V i))
  have hA : A.e (V i) le_rfl z = 1 :=
    residueLineGenerator (chartRestrictIso g i) z (residueChartRestrictGenerator g i)
  let zW := chartRes hW z
  have hAW : A.e W hW zW = 1 := by
    change A.e W hW ((chartModule V g).presheaf.map (homOfLE hW).op z) = 1
    rw [A.res (V i) W le_rfl hW z,hA,map_one]
  have hCW : chartSections g i hW zW = 1 := by
    rw [chartSections_res g i (le_refl (V i)) hW z]
    simp only [z,LinearEquiv.apply_symm_apply,map_one]
  ext w
  have hw : w = chartSections g i hW w • zW := by
    apply (chartSections g i hW).injective
    rw [map_smul,hCW,smul_eq_mul,mul_one]
  change A.e W hW w = chartSections g i hW w
  calc
    _ = A.e W hW (chartSections g i hW w • zW) := congrArg (A.e W hW) hw
    _ = _ := by rw [map_smul,hAW,smul_eq_mul,mul_one]

open NumberField
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : ArithCoh.DRR.Divisor.RelEffCartierDivisor C.f)

/-- The ORIGINAL restriction-iso normal frame has EXACT inverse determinant
cocycle; its scalar normalization is proved, not inferred from rank one. -/
theorem actualResidueNormalCoordinates_transition (i j : actualResidueFrameIndex C)
    (W : C.X.Opens) (hi : W ≤ actualResidueFrameOpen C E i)
    (hj : W ≤ actualResidueFrameOpen C E j) :
    lineTransition (actualResidueNormalCoordinates C E i) (actualResidueNormalCoordinates C E j) W hi hj =
      resO (le_inf (hi.trans (inf_le_left.trans inf_le_left))
        (hj.trans (inf_le_left.trans inf_le_left)))
        ((normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)).transition i.1 j.1) := by
  unfold lineTransition actualResidueNormalCoordinates
  dsimp only [ModuleTrivialOn.mono]
  rw [chartFrameCoordinates_eq,chartFrameCoordinates_eq]
  have h := chartSections_transition
    (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) i.1 j.1
    (le_inf (hi.trans (inf_le_left.trans inf_le_left)) (hj.trans (inf_le_left.trans inf_le_left)))
    ((chartSections (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) j.1
      (hj.trans (inf_le_left.trans inf_le_left))).symm 1)
  simpa only [LinearEquiv.apply_symm_apply,mul_one] using h

private theorem mappedChartFrame_generator {Y : Scheme.{0}} (M : Y.Modules)
    {ι : Type} {V : ι → Y.Opens} (g : ChartCocycle V)
    (e : M ≅ chartModule V g) (i : ι) :
    (((Scheme.Modules.restrictFunctor (V i).ι).mapIso e) ≪≫ chartRestrictIso g i).hom.app ⊤
      (M.presheaf.map (eqToHom (V i).ι_image_top).op
        (e.inv.app (V i) ((chartSections g i le_rfl).symm 1))) =
      (1 : Γ((V i).toScheme,⊤)) := by
  let z := (chartSections g i le_rfl).symm (1 : Γ(Y,V i))
  change (chartRestrictIso g i).hom.app ⊤
    (e.hom.val.app (op ((V i).ι ''ᵁ ⊤))
      (M.val.map (eqToHom (V i).ι_image_top).op (e.inv.app (V i) z))) =
      (1 : Γ((V i).toScheme,⊤))
  have hn := PresheafOfModules.naturality_apply e.hom.val
    (eqToHom (V i).ι_image_top).op (e.inv.app (V i) z)
  rw [hn]
  have he : e.hom.val.app (op (V i)) (e.inv.app (V i) z) = z := by
    change e.hom.app (V i) (e.inv.app (V i) z) = z
    rw [←ConcreteCategory.comp_apply,←Scheme.Modules.Hom.comp_app,e.inv_hom_id]
    rfl
  rw [he]
  exact residueChartRestrictGenerator g i

private theorem mappedChartFrameCoordinates_eq {Y : Scheme.{0}} (M : Y.Modules)
    {ι : Type} {V : ι → Y.Opens} (g : ChartCocycle V)
    (e : M ≅ chartModule V g) (i : ι) (W : Y.Opens) (hW : W ≤ V i)
    (w : Γ(M,W)) :
    (lineCoordinatesOfRestrictionIso
      (((Scheme.Modules.restrictFunctor (V i).ι).mapIso e) ≪≫ chartRestrictIso g i)).e W hW w =
      chartSections g i hW (e.hom.app W w) := by
  let T := ((Scheme.Modules.restrictFunctor (V i).ι).mapIso e) ≪≫ chartRestrictIso g i
  let A := lineCoordinatesOfRestrictionIso T
  let z := e.inv.app (V i) ((chartSections g i le_rfl).symm (1 : Γ(Y,V i)))
  have hA : A.e (V i) le_rfl z = 1 :=
    residueLineGenerator T z (mappedChartFrame_generator M g e i)
  let zW := M.presheaf.map (homOfLE hW).op z
  have hAW : A.e W hW zW = 1 := by
    rw [A.res (V i) W le_rfl hW z,hA,map_one]
  have hCW : chartSections g i hW (e.hom.app W zW) = 1 := by
    have hn := PresheafOfModules.naturality_apply e.hom.val (homOfLE hW).op z
    change chartSections g i hW (e.hom.val.app (op W) (M.val.map (homOfLE hW).op z)) = 1
    rw [hn]
    have he : e.hom.val.app (op (V i)) z = (chartSections g i le_rfl).symm 1 := by
      change e.hom.app (V i) (e.inv.app (V i) _) = _
      rw [←ConcreteCategory.comp_apply,←Scheme.Modules.Hom.comp_app,e.inv_hom_id]
      rfl
    rw [he]
    change chartSections g i hW (chartRes hW _) = 1
    rw [chartSections_res g i le_rfl hW]
    simp only [LinearEquiv.apply_symm_apply,map_one]
  have hw : w = chartSections g i hW (e.hom.app W w) • zW := by
    apply (ArithCoh.DRR.Divisor.appLinearEquiv e W).injective
    apply (chartSections g i hW).injective
    change chartSections g i hW (e.hom.app W w) =
      chartSections g i hW (e.hom.app W (chartSections g i hW (e.hom.app W w) • zW))
    rw [Scheme.Modules.Hom.app_smul,map_smul,hCW,smul_eq_mul,mul_one]
  change A.e W hW w = _
  calc
    _ = A.e W hW (chartSections g i hW (e.hom.app W w) • zW) := congrArg (A.e W hW) hw
    _ = _ := by rw [map_smul,hAW,smul_eq_mul,mul_one]

/-- The SAME original residue frame iso induces EXACTLY the originally
constructed tensor coordinates,including its literal unit normalization. -/
theorem actualHorizontalResidueFrame_coordinates (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k)
    (s : Γ(actualHorizontalResidueLine C E,W)) :
    (lineCoordinatesOfRestrictionIso (actualHorizontalResidueFrame C E k)).e W hW s =
      (actualHorizontalResidueCoordinates C E k).e W hW s := by
  exact mappedChartFrameCoordinates_eq (actualHorizontalResidueLine C E) _
    (ArithCoh.SerreLambda.tensorLineFrameIso (actualResidueFrameOpen C E)
      (actualResidueOmegaCoordinates C E) (actualResidueInverseCoordinates C E)
      (actualResidueFrameOpen_covers C E)) k W hW s

end ArithCoh.Faltings.RiemannRochConstruction.FrameTransport
