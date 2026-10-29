import FaltingsRRActualResidueFrameCovariance
import RequestProject.SerreLambda.ExtGlobalConormalUnitTransport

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


open ArithCoh.SerreLambda

private theorem residuePullbackChartUnit
    {S T X Y : Scheme.{0}}
    (i : X ⟶ Y) (g : S ⟶ X) (p : S ⟶ T) (q : T ⟶ Y)
    [IsOpenImmersion g] [IsOpenImmersion q]
    (h : g ≫ i = p ≫ q)
    (M : Y.Modules) (N : T.Modules) (P : S.Modules)
    (e : M.restrict q ≅ N)
    (a : (Scheme.Modules.pullback p).obj N ≅ P)
    (U : Y.Opens)
    (hg : g ⁻¹ᵁ (i ⁻¹ᵁ U) = ⊤)
    (hq : q ⁻¹ᵁ U = ⊤) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app U ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        ((Scheme.Modules.pullback i).obj M)).app (i ⁻¹ᵁ U) ≫
      ((Scheme.Modules.pullback g).obj
        ((Scheme.Modules.pullback i).obj M)).presheaf.map
          (eqToHom hg.symm).op ≫
      ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app
        ((Scheme.Modules.pullback i).obj M)).app ⊤ ≫
      ((Scheme.Modules.restrictFunctorIsoPullback g).app
          ((Scheme.Modules.pullback i).obj M) ≪≫
        (Scheme.Modules.pullbackComp g i).app M ≪≫
        (Scheme.Modules.pullbackCongr h).app M ≪≫
        (Scheme.Modules.pullbackComp p q).symm.app M ≪≫
        (Scheme.Modules.pullback p).mapIso
          ((Scheme.Modules.restrictFunctorIsoPullback q).symm.app M ≪≫ e) ≪≫
        a).hom.app ⊤ =
    ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M).app U ≫
      ((Scheme.Modules.pullback q).obj M).presheaf.map
        (eqToHom hq.symm).op ≫
      ((Scheme.Modules.restrictFunctorIsoPullback q).inv.app M).app ⊤ ≫
      e.hom.app ⊤ ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤ ≫
      a.hom.app ⊤ := by
  let F : X.Modules := (Scheme.Modules.pullback i).obj M
  let G : S.Modules := (Scheme.Modules.pullback g).obj F
  let H : S.Modules := (Scheme.Modules.pullback (g ≫ i)).obj M
  let J : S.Modules := (Scheme.Modules.pullback (p ≫ q)).obj M
  let Q : T.Modules := (Scheme.Modules.pullback q).obj M
  let R : S.Modules := (Scheme.Modules.pullback p).obj Q
  let L : S.Modules := (Scheme.Modules.pullback p).obj N
  let c : G ⟶ H := (Scheme.Modules.pullbackComp g i).hom.app M
  let d : H ⟶ J := (Scheme.Modules.pullbackCongr h).hom.app M
  let b : J ⟶ R := (Scheme.Modules.pullbackComp p q).inv.app M
  let β : Q ⟶ N := (Scheme.Modules.restrictFunctorIsoPullback q).inv.app M ≫ e.hom
  let ui := ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app U
  let ug := ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app (i ⁻¹ᵁ U)
  let ugi := ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).unit.app M).app U
  let upq := ((Scheme.Modules.pullbackPushforwardAdjunction (p ≫ q)).unit.app M).app U
  let uq := ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M).app U
  let upQ : Q ⟶ (Scheme.Modules.pushforward p).obj R :=
    (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app Q
  let upN : N ⟶ (Scheme.Modules.pushforward p).obj L :=
    (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N
  have hgi : (g ≫ i) ⁻¹ᵁ U = ⊤ := by
    simpa only [Scheme.Hom.comp_preimage] using hg
  have hpq : (p ≫ q) ⁻¹ᵁ U = ⊤ := by
    simp only [Scheme.Hom.comp_preimage, hq, Scheme.Hom.preimage_top]
  let tG := G.presheaf.map (eqToHom hg.symm).op
  let tH := H.presheaf.map (eqToHom hgi.symm).op
  let tJ := J.presheaf.map (eqToHom hpq.symm).op
  let tR := R.presheaf.map (eqToHom hpq.symm).op
  let tQ := Q.presheaf.map (eqToHom hq.symm).op
  have hc : tG ≫ c.app ⊤ = c.app ((g ≫ i) ⁻¹ᵁ U) ≫ tH :=
    c.mapPresheaf.naturality (eqToHom hgi.symm).op
  have hu₁ : ui ≫ ug ≫ tG ≫ c.app ⊤ = ugi ≫ tH := by
    calc
      _ = (ui ≫ ug ≫ c.app ((g ≫ i) ⁻¹ᵁ U)) ≫ tH := by
        rw [hc]
        simp only [Category.assoc]
      _ = _ := by
        simpa only [Category.assoc] using congrArg
          (fun k : M.presheaf.obj (op U) ⟶ H.presheaf.obj (op ((g ≫ i) ⁻¹ᵁ U)) =>
            k ≫ tH) (pullbackUnit_comp_app g i M U)
  have hd : tH ≫ d.app ⊤ =
      d.app ((g ≫ i) ⁻¹ᵁ U) ≫ J.presheaf.map (eqToHom hgi.symm).op :=
    d.mapPresheaf.naturality (eqToHom hgi.symm).op
  have ht : J.presheaf.map (eqToHom hgi.symm).op =
      ((Scheme.Modules.pushforwardCongr h).hom.app J).app U ≫ tJ := by
    rw [Scheme.Modules.pushforwardCongr_hom_app_app]
    change J.presheaf.map _ = J.presheaf.map _ ≫ J.presheaf.map _
    rw [← J.presheaf.map_comp]
    exact congrArg J.presheaf.map (Subsingleton.elim _ _)
  have hcongr := congrArg
    (fun k : M ⟶ (Scheme.Modules.pushforward (p ≫ q)).obj J => k.app U)
    (pullbackUnit_congr h M)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at hcongr
  have hu₂ : ugi ≫ tH ≫ d.app ⊤ = upq ≫ tJ := by
    calc
      _ = (ugi ≫ d.app ((g ≫ i) ⁻¹ᵁ U) ≫
          ((Scheme.Modules.pushforwardCongr h).hom.app J).app U) ≫ tJ := by
        rw [hd, ht]
        simp only [Category.assoc]
      _ = _ := by
        simpa only [Category.assoc] using congrArg
          (fun k : M.presheaf.obj (op U) ⟶ J.presheaf.obj (op ((p ≫ q) ⁻¹ᵁ U)) =>
            k ≫ tJ) hcongr
  have hb : tJ ≫ b.app ⊤ = b.app ((p ≫ q) ⁻¹ᵁ U) ≫ tR :=
    b.mapPresheaf.naturality (eqToHom hpq.symm).op
  have hη := upQ.mapPresheaf.naturality (eqToHom hq.symm).op
  simp only [Scheme.Modules.mapPresheaf_app,
    Scheme.Modules.pushforward_obj_presheaf_map] at hη
  have hpre : ((Opens.map p.base).map (eqToHom hq.symm)).op =
      (eqToHom hpq.symm).op := Subsingleton.elim _ _
  rw [hpre] at hη
  change tQ ≫ upQ.app ⊤ = upQ.app (q ⁻¹ᵁ U) ≫ tR at hη
  have hu₃ : upq ≫ tJ ≫ b.app ⊤ = uq ≫ tQ ≫ upQ.app ⊤ := by
    calc
      _ = (upq ≫ b.app ((p ≫ q) ⁻¹ᵁ U)) ≫ tR := by
        rw [hb]
        simp only [Category.assoc]
      _ = (uq ≫ upQ.app (q ⁻¹ᵁ U)) ≫ tR := by
        simpa only [Category.assoc] using congrArg
          (fun k : M.presheaf.obj (op U) ⟶ R.presheaf.obj (op ((p ≫ q) ⁻¹ᵁ U)) =>
            k ≫ tR) (pullbackUnit_comp_inv_app p q M U).symm
      _ = _ := by
        rw [Category.assoc, ← hη]
  have hβ := congrArg
    (fun k : Q ⟶ (Scheme.Modules.pushforward p).obj L => k.app ⊤)
    ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.naturality β)
  simp only [Scheme.Modules.Hom.comp_app, Functor.comp_map, Functor.id_map,
    Scheme.Modules.pushforward_map_app, Scheme.Hom.preimage_top] at hβ
  change β.app ⊤ ≫ upN.app ⊤ =
    upQ.app ⊤ ≫ ((Scheme.Modules.pullback p).map β).app ⊤ at hβ
  have hcancel (k : G.presheaf.obj (op ⊤) ⟶ P.presheaf.obj (op ⊤)) :
      ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app F).app ⊤ ≫
        ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app F).app ⊤ ≫ k = k := by
    rw [← Category.assoc, ← Scheme.Modules.Hom.comp_app,
      Iso.inv_hom_id_app, Scheme.Modules.Hom.id_app, Category.id_comp]
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    Scheme.Modules.Hom.comp_app]
  change ui ≫ ug ≫ tG ≫
      ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app F).app ⊤ ≫
      ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app F).app ⊤ ≫
      c.app ⊤ ≫ d.app ⊤ ≫ b.app ⊤ ≫
      ((Scheme.Modules.pullback p).map β).app ⊤ ≫ a.hom.app ⊤ =
    uq ≫ tQ ≫ ((Scheme.Modules.restrictFunctorIsoPullback q).inv.app M).app ⊤ ≫
      e.hom.app ⊤ ≫ upN.app ⊤ ≫ a.hom.app ⊤
  rw [hcancel]
  calc
    _ = (ui ≫ ug ≫ tG ≫ c.app ⊤) ≫ d.app ⊤ ≫ b.app ⊤ ≫
        ((Scheme.Modules.pullback p).map β).app ⊤ ≫ a.hom.app ⊤ := by
      simp only [Category.assoc]
    _ = (ugi ≫ tH ≫ d.app ⊤) ≫ b.app ⊤ ≫
        ((Scheme.Modules.pullback p).map β).app ⊤ ≫ a.hom.app ⊤ := by
      rw [hu₁]
      simp only [Category.assoc]
    _ = (upq ≫ tJ ≫ b.app ⊤) ≫
        ((Scheme.Modules.pullback p).map β).app ⊤ ≫ a.hom.app ⊤ := by
      rw [hu₂]
      simp only [Category.assoc]
    _ = (uq ≫ tQ ≫ upQ.app ⊤) ≫
        ((Scheme.Modules.pullback p).map β).app ⊤ ≫ a.hom.app ⊤ := by rw [hu₃]
    _ = _ := by
      simpa only [β, Scheme.Modules.Hom.comp_app, Category.assoc] using congrArg
        (fun k : Q.presheaf.obj (op ⊤) ⟶ L.presheaf.obj (op ⊤) =>
          uq ≫ tQ ≫ k ≫ a.hom.app ⊤) hβ.symm

private theorem residuePullbackUnitTop {S T : Scheme.{0}} (f : S ⟶ T)
    (s : Γ(T, ⊤)) :
    (pullbackUnitIso f).hom.app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit T.ringCatSheaf)).app ⊤ s) = f.app ⊤ s := by
  have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    f.toRingCatSheafHom
  rw [Adjunction.homEquiv_unit] at h
  exact ConcreteCategory.congr_hom
    (congrArg (fun k => Scheme.Modules.Hom.app k (⊤ : T.Opens)) h) s

@[reassoc]
private theorem residueOpenPullbackUnit {X : Scheme.{0}}
    (F : X.Modules) (U : X.Opens) :
    ((Scheme.Modules.pullbackPushforwardAdjunction U.ι).unit.app F).app U ≫
      ((Scheme.Modules.pullback U.ι).obj F).presheaf.map
        (eqToHom U.ι_preimage_self.symm).op ≫
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app F).app ⊤ =
    F.presheaf.map (eqToHom U.ι_image_top).op := by
  let e := (Scheme.Modules.restrictFunctorIsoPullback U.ι).app F
  have hu := congrArg (fun k : F ⟶ (Scheme.Modules.pushforward U.ι).obj
      ((Scheme.Modules.pullback U.ι).obj F) => k.app U)
    (pullbackUnit_restrict U.ι F)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at hu
  rw [← hu]
  simp only [Category.assoc]
  have hn := e.inv.mapPresheaf.naturality (eqToHom U.ι_preimage_self.symm).op
  change ((Scheme.Modules.pullback U.ι).obj F).presheaf.map
      (eqToHom U.ι_preimage_self.symm).op ≫ e.inv.app ⊤ =
    e.inv.app (U.ι ⁻¹ᵁ U) ≫ (F.restrict U.ι).presheaf.map
      (eqToHom U.ι_preimage_self.symm).op at hn
  dsimp only [e, Iso.app_inv] at hn
  have hcancel : e.hom.app (U.ι ⁻¹ᵁ U) ≫ e.inv.app (U.ι ⁻¹ᵁ U) ≫
      (F.restrict U.ι).presheaf.map (eqToHom U.ι_preimage_self.symm).op =
    (F.restrict U.ι).presheaf.map (eqToHom U.ι_preimage_self.symm).op := by
    rw [← Category.assoc, ← Scheme.Modules.Hom.comp_app, e.hom_inv_id,
      Scheme.Modules.Hom.id_app, Category.id_comp]
  rw [hn]
  change ((Scheme.Modules.restrictAdjunction U.ι).unit.app F).app U ≫
    (e.hom.app (U.ι ⁻¹ᵁ U) ≫ e.inv.app (U.ι ⁻¹ᵁ U) ≫
      (F.restrict U.ι).presheaf.map (eqToHom U.ι_preimage_self.symm).op) = _
  rw [hcancel]
  rw [Scheme.Modules.restrictAdjunction_unit_app_app, Scheme.Modules.restrict_map,
    ← F.presheaf.map_comp]
  exact congrArg F.presheaf.map (Subsingleton.elim _ _)

private theorem residuePullbackLocalFrameUnit {X Y : Scheme.{0}} (f : X ⟶ Y)
    (F : Y.Modules) (U : Y.Opens)
    (t : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (s : Γ(F, U)) :
    (pullbackLocalFrame f F U t).hom.app ⊤
        (((Scheme.Modules.pullback f).obj F).presheaf.map
          (eqToHom (f ⁻¹ᵁ U).ι_image_top).op
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app U s)) =
      (f ∣_ U).app ⊤
        (t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s)) := by
  have hc := residuePullbackChartUnit
    (S := (f ⁻¹ᵁ U).toScheme) (T := U.toScheme) (X := X) (Y := Y)
    f (f ⁻¹ᵁ U).ι (f ∣_ U) U.ι (morphismRestrict_ι f U).symm
    F (SheafOfModules.unit U.toScheme.ringCatSheaf)
    (SheafOfModules.unit (f ⁻¹ᵁ U).toScheme.ringCatSheaf)
    t (pullbackUnitIso (f ∣_ U)) U (f ⁻¹ᵁ U).ι_preimage_self U.ι_preimage_self
  rw [residueOpenPullbackUnit_assoc
      ((Scheme.Modules.pullback f).obj F) (f ⁻¹ᵁ U),
    residueOpenPullbackUnit_assoc F U] at hc
  have hs := ConcreteCategory.congr_hom hc s
  simp only [ConcreteCategory.comp_apply] at hs
  have hu := residuePullbackUnitTop (S := (f ⁻¹ᵁ U).toScheme) (T := U.toScheme)
    (f ∣_ U) (t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s))
  have hs' := hs.trans hu
  simpa only [pullbackLocalFrame, pullbackRestrictionIso, Iso.trans_hom,
    Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] using hs'

/-- A literal unit generator remains normalized in the existing coordinates
of the fixed pullback frame. -/
private theorem residuePullbackLineGenerator {X Y : Scheme.{0}} (f : X ⟶ Y)
    (F : Y.Modules) (U : Y.Opens)
    (t : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (s : Γ(F, U))
    (hs : t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (1 : Γ(U.toScheme, ⊤))) :
    (lineCoordinatesOfRestrictionIso (pullbackLocalFrame f F U t)).e
      (f ⁻¹ᵁ U) le_rfl
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app F).app U s) = 1 := by
  apply residueLineGenerator
  rw [residuePullbackLocalFrameUnit, hs]
  change (f ∣_ U).app ⊤ (1 : Γ(U.toScheme, ⊤)) =
    (1 : Γ((f ⁻¹ᵁ U).toScheme, ⊤))
  exact ((f ∣_ U).app ⊤).hom.map_one


attribute [local irreducible] lineCoordinatesOfRestrictionIso

section PullbackSections
variable {S₁ T₁ : Scheme.{0}} (p₁ : S₁ ⟶ T₁) (M₁ : T₁.Modules)

/-- The actual adjunction unit, with its codomain presented as the original
pullback sections so that their source-ring scalar action is explicit. -/
private def residuePullbackSection (V : T₁.Opens) :
    Γ(M₁, V) →+ Γ((Scheme.Modules.pullback p₁).obj M₁, p₁ ⁻¹ᵁ V) :=
  (((Scheme.Modules.pullbackPushforwardAdjunction p₁).unit.app M₁).app V).hom

private theorem residuePullbackSection_res {U V : T₁.Opens} (h : V ≤ U) (s : Γ(M₁, U)) :
    residuePullbackSection p₁ M₁ V (M₁.presheaf.map (homOfLE h).op s) =
      ((Scheme.Modules.pullback p₁).obj M₁).presheaf.map
        (homOfLE (p₁.preimage_mono h)).op (residuePullbackSection p₁ M₁ U s) :=
  PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullbackPushforwardAdjunction p₁).unit.app M₁).val (homOfLE h).op s

private theorem residuePullbackSection_smul (V : T₁.Opens) (r : Γ(T₁, V)) (s : Γ(M₁, V)) :
    residuePullbackSection p₁ M₁ V (r • s) =
      (p₁.app V r) • residuePullbackSection p₁ M₁ V s :=
  (((Scheme.Modules.pullbackPushforwardAdjunction p₁).unit.app M₁).val.app (op V)).hom.map_smul r s

/-- Convert the checked unit-generator theorem to the explicit pullback
section carrier while its sheaf and frame are still abstract. -/
private theorem residuePullbackLineGeneratorTyped (U : T₁.Opens)
    (t : M₁.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)
    (s : Γ(M₁, U))
    (hs : t.hom.app ⊤ (M₁.presheaf.map (eqToHom U.ι_image_top).op s) =
      (1 : Γ(U.toScheme, ⊤))) :
    (lineCoordinatesOfRestrictionIso (pullbackLocalFrame p₁ M₁ U t)).e
      (p₁ ⁻¹ᵁ U) le_rfl (residuePullbackSection p₁ M₁ U s) = 1 :=
  residuePullbackLineGenerator (X := S₁) (Y := T₁) p₁ M₁ U t s hs

/-- Restrict a previously normalized generator before substituting concrete
coordinates or chart modules. -/
private theorem residuePullbackGeneratorRestrict {U : T₁.Opens}
    (A : ModuleTrivialOn ((Scheme.Modules.pullback p₁).obj M₁) (p₁ ⁻¹ᵁ U))
    (s : Γ(M₁, U)) (hs : A.e (p₁ ⁻¹ᵁ U) le_rfl (residuePullbackSection p₁ M₁ U s) = 1)
    {V : T₁.Opens} (h : V ≤ U) :
    A.e (p₁ ⁻¹ᵁ V) (p₁.preimage_mono h)
      (residuePullbackSection p₁ M₁ V (M₁.presheaf.map (homOfLE h).op s)) = 1 := by
  rw [residuePullbackSection_res,
    A.res (p₁ ⁻¹ᵁ U) (p₁ ⁻¹ᵁ V) le_rfl (p₁.preimage_mono h), hs, map_one]

/-- The source-ring coefficient of two genuinely normalized pullback
generators, proved with abstract sheaves and explicit section carriers. -/
private theorem residuePullbackTransitionOfGenerators {U U' V : T₁.Opens}
    (A : ModuleTrivialOn ((Scheme.Modules.pullback p₁).obj M₁) (p₁ ⁻¹ᵁ U))
    (B : ModuleTrivialOn ((Scheme.Modules.pullback p₁).obj M₁) (p₁ ⁻¹ᵁ U'))
    (ha : V ≤ U) (hb : V ≤ U')
    (ea eb : Γ(M₁, V) ≃ₗ[Γ(T₁, V)] Γ(T₁, V))
    (hsa : A.e (p₁ ⁻¹ᵁ V) (p₁.preimage_mono ha)
      (residuePullbackSection p₁ M₁ V (ea.symm 1)) = 1)
    (hsb : B.e (p₁ ⁻¹ᵁ V) (p₁.preimage_mono hb)
      (residuePullbackSection p₁ M₁ V (eb.symm 1)) = 1) :
    lineTransition A B (p₁ ⁻¹ᵁ V) (p₁.preimage_mono ha) (p₁.preimage_mono hb) =
      p₁.app V (ea (eb.symm 1)) := by
  have hbunit : (B.e (p₁ ⁻¹ᵁ V) (p₁.preimage_mono hb)).symm 1 =
      residuePullbackSection p₁ M₁ V (eb.symm 1) := by
    apply (B.e (p₁ ⁻¹ᵁ V) (p₁.preimage_mono hb)).injective
    rw [LinearEquiv.apply_symm_apply, hsb]
  have hs : eb.symm 1 = ea (eb.symm 1) • ea.symm 1 := by
    apply ea.injective
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  change A.e (p₁ ⁻¹ᵁ V) (p₁.preimage_mono ha)
      ((B.e (p₁ ⁻¹ᵁ V) (p₁.preimage_mono hb)).symm 1) = _
  rw [hbunit]
  have hp := congrArg (residuePullbackSection p₁ M₁ V) hs
  rw [residuePullbackSection_smul] at hp
  calc
    _ = A.e (p₁ ⁻¹ᵁ V) (p₁.preimage_mono ha)
        ((p₁.app V (ea (eb.symm 1))) • residuePullbackSection p₁ M₁ V (ea.symm 1)) :=
      congrArg (A.e (p₁ ⁻¹ᵁ V) (p₁.preimage_mono ha)) hp
    _ = _ := by rw [map_smul, hsa, smul_eq_mul, mul_one]

end PullbackSections


/-- The original frame iso takes its SAME original tensor-coordinate unit
generator to literal one, before any divisor pullback. -/
theorem actualHorizontalResidueFrame_unit (k : actualResidueFrameIndex C) :
    (actualHorizontalResidueFrame C E k).hom.app ⊤
      ((actualHorizontalResidueLine C E).presheaf.map
        (eqToHom (actualResidueFrameOpen C E k).ι_image_top).op
        (((actualHorizontalResidueCoordinates C E k).e (actualResidueFrameOpen C E k) le_rfl).symm 1)) =
      (1 : Γ((actualResidueFrameOpen C E k).toScheme,⊤)) := by
  exact mappedChartFrame_generator (actualHorizontalResidueLine C E) _
    (ArithCoh.SerreLambda.tensorLineFrameIso (actualResidueFrameOpen C E)
      (actualResidueOmegaCoordinates C E) (actualResidueInverseCoordinates C E)
      (actualResidueFrameOpen_covers C E)) k

/-- The literal actual E-pullback unit section retains coefficient one in
SAME original residue restriction frame. No pullback scalar is supplied. -/
theorem actualHorizontalResidueRestriction_generator (k : actualResidueFrameIndex C) :
    (actualHorizontalResidueRestrictionCoordinates C E k).e
      (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) le_rfl
      ((((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app
        (actualHorizontalResidueLine C E)).app (actualResidueFrameOpen C E k))
        (((actualHorizontalResidueCoordinates C E k).e (actualResidueFrameOpen C E k) le_rfl).symm 1)) = 1 := by
  unfold actualHorizontalResidueRestrictionCoordinates actualHorizontalResidueRestrictionFrame
  exact residuePullbackLineGenerator E.ι (actualHorizontalResidueLine C E)
    (actualResidueFrameOpen C E k) (actualHorizontalResidueFrame C E k) _
    (actualHorizontalResidueFrame_unit C E k)

private theorem actualRestrictionGenerator_on (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    (actualHorizontalResidueRestrictionCoordinates C E k).e (E.ι ⁻¹ᵁ W)
      (E.ι.preimage_mono hW)
      (residuePullbackSection E.ι (actualHorizontalResidueLine C E) W
        (((actualHorizontalResidueCoordinates C E k).e W hW).symm 1)) = 1 := by
  let U := actualResidueFrameOpen C E k
  let z := ((actualHorizontalResidueCoordinates C E k).e U le_rfl).symm (1 : Γ(C.X,U))
  have hr : (actualHorizontalResidueLine C E).presheaf.map (homOfLE hW).op z =
      ((actualHorizontalResidueCoordinates C E k).e W hW).symm 1 := by
    simpa only [map_one] using ModuleTrivialOn.symm_res
      (actualHorizontalResidueCoordinates C E k) U W le_rfl hW (1 : Γ(C.X,U))
  have h := residuePullbackGeneratorRestrict E.ι (actualHorizontalResidueLine C E)
    (actualHorizontalResidueRestrictionCoordinates C E k) z
    (actualHorizontalResidueRestriction_generator C E k) hW
  rw [hr] at h
  exact h

/-- SAME original residue frame transitions pull back by the LITERAL actual
Cartier structure map. Both generator normalizations are produced above. -/
theorem actualHorizontalResidueRestriction_transition (i j : actualResidueFrameIndex C)
    (W : C.X.Opens) (hi : W ≤ actualResidueFrameOpen C E i)
    (hj : W ≤ actualResidueFrameOpen C E j) :
    lineTransition (actualHorizontalResidueRestrictionCoordinates C E i)
      (actualHorizontalResidueRestrictionCoordinates C E j) (E.ι ⁻¹ᵁ W)
      (E.ι.preimage_mono hi) (E.ι.preimage_mono hj) =
    E.ι.app W (lineTransition (actualHorizontalResidueCoordinates C E i)
      (actualHorizontalResidueCoordinates C E j) W hi hj) := by
  exact residuePullbackTransitionOfGenerators E.ι (actualHorizontalResidueLine C E)
    (actualHorizontalResidueRestrictionCoordinates C E i)
    (actualHorizontalResidueRestrictionCoordinates C E j) hi hj
    ((actualHorizontalResidueCoordinates C E i).e W hi)
    ((actualHorizontalResidueCoordinates C E j).e W hj)
    (actualRestrictionGenerator_on C E i W hi) (actualRestrictionGenerator_on C E j W hj)

/-- EVERY actual residue-restriction section has the EXACT pullback of the
original three-factor coefficient cocycle; no hidden frame rescaling. -/
theorem actualHorizontalResidueRestriction_coordinates_transition
    (i j : actualResidueFrameIndex C) (W : C.X.Opens)
    (hi : W ≤ actualResidueFrameOpen C E i) (hj : W ≤ actualResidueFrameOpen C E j)
    (s : Γ(actualHorizontalResidueRestriction C E,E.ι ⁻¹ᵁ W)) :
    (actualHorizontalResidueRestrictionCoordinates C E i).e (E.ι ⁻¹ᵁ W) (E.ι.preimage_mono hi) s =
      E.ι.app W
        ((lineTransition (actualResidueNormalCoordinates C E i) (actualResidueNormalCoordinates C E j) W hi hj *
          lineTransition (actualResidueAmbientCoordinates C E i) (actualResidueAmbientCoordinates C E j) W hi hj) *
          lineTransition (actualResidueInverseCoordinates C E i) (actualResidueInverseCoordinates C E j) W hi hj) *
        (actualHorizontalResidueRestrictionCoordinates C E j).e (E.ι ⁻¹ᵁ W) (E.ι.preimage_mono hj) s := by
  rw [lineTransition_apply (actualHorizontalResidueRestrictionCoordinates C E i)
    (actualHorizontalResidueRestrictionCoordinates C E j) (E.ι ⁻¹ᵁ W)
    (E.ι.preimage_mono hi) (E.ι.preimage_mono hj) s,
    actualHorizontalResidueRestriction_transition C E i j W hi hj]
  have h := actualHorizontalResidueCoordinates_transition C E i j W hi hj
    (((actualHorizontalResidueCoordinates C E j).e W hj).symm 1)
  rw [LinearEquiv.apply_symm_apply,mul_one] at h
  change lineTransition (actualHorizontalResidueCoordinates C E i)
    (actualHorizontalResidueCoordinates C E j) W hi hj = _ at h
  rw [h]

section ResiduePullbackChart
variable {S₂ T₂ : Scheme.{0}} (p₂ : S₂ ⟶ T₂) {ι₂ : Type}
    {V₂ : ι₂ → T₂.Opens} (g₂ : ChartCocycle V₂)

private def residuePullbackChartFullGenerator (a : ι₂) :=
  residuePullbackLineGeneratorTyped   p₂ (chartModule V₂ g₂) (V₂ a)
    (chartRestrictIso g₂ a) ((chartSections g₂ a (le_refl (V₂ a))).symm 1)
    (residueChartRestrictGenerator g₂ a)

/-- Pullback of the original chart generator, on every ambient refinement,
has coordinate one in the fixed actual pullback frame. -/
private theorem residuePullbackChartGenerator (a : ι₂) {V : T₂.Opens}
    (ha : V ≤ V₂ a) :
    (lineCoordinatesOfRestrictionIso
        (pullbackLocalFrame p₂ (chartModule V₂ g₂) (V₂ a) (chartRestrictIso g₂ a))).e
      (p₂ ⁻¹ᵁ V) (p₂.preimage_mono ha)
      (residuePullbackSection p₂ (chartModule V₂ g₂) V ((chartSections g₂ a ha).symm 1)) = 1 := by
  let s := (chartSections g₂ a le_rfl).symm (1 : Γ(T₂, V₂ a))
  have hres : (chartModule V₂ g₂).presheaf.map (homOfLE ha).op s =
      (chartSections g₂ a ha).symm 1 := by
    apply (chartSections g₂ a ha).injective
    change chartSections g₂ a ha (chartRes ha s) = _
    rw [chartSections_res g₂ a le_rfl ha s,LinearEquiv.apply_symm_apply]
    simp only [LinearEquiv.apply_symm_apply,map_one]
  have hgen := residuePullbackGeneratorRestrict    
    p₂ (chartModule V₂ g₂)
    (lineCoordinatesOfRestrictionIso
      (pullbackLocalFrame p₂ (chartModule V₂ g₂) (V₂ a) (chartRestrictIso g₂ a)))
    s (residuePullbackChartFullGenerator   p₂ g₂ a) ha
  rw [hres] at hgen
  exact hgen

/-- Actual pullback-coordinate transition on an ambient common subopen.
No transition datum is supplied: it is the original chart coefficient. -/
private theorem residuePullbackChartTransition (a b : ι₂) {V : T₂.Opens}
    (ha : V ≤ V₂ a) (hb : V ≤ V₂ b) :
    lineTransition
        (lineCoordinatesOfRestrictionIso
          (pullbackLocalFrame p₂ (chartModule V₂ g₂) (V₂ a) (chartRestrictIso g₂ a)))
        (lineCoordinatesOfRestrictionIso
          (pullbackLocalFrame p₂ (chartModule V₂ g₂) (V₂ b) (chartRestrictIso g₂ b)))
        (p₂ ⁻¹ᵁ V) (p₂.preimage_mono ha) (p₂.preimage_mono hb) =
      p₂.app V (chartSections g₂ a ha ((chartSections g₂ b hb).symm 1)) := by
  have hresult := residuePullbackTransitionOfGenerators  
      
    p₂ (chartModule V₂ g₂)
    (lineCoordinatesOfRestrictionIso
      (pullbackLocalFrame p₂ (chartModule V₂ g₂) (V₂ a) (chartRestrictIso g₂ a)))
    (lineCoordinatesOfRestrictionIso
      (pullbackLocalFrame p₂ (chartModule V₂ g₂) (V₂ b) (chartRestrictIso g₂ b))) ha hb
    (chartSections g₂ a ha) (chartSections g₂ b hb)
    (residuePullbackChartGenerator    p₂ g₂ a ha)
    (residuePullbackChartGenerator    p₂ g₂ b hb)
  exact hresult


end ResiduePullbackChart

/-- SAME original ambient canonical coordinate has EXACT PN cocycle on
an actual original embedding preimage. Both pullback units are produced. -/
theorem actualResidueAmbientCoordinates_PN (i j : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (NumberField.RingOfIntegers K) C.dimension).Opens)
    (hi : C.embedding ⁻¹ᵁ V ≤ actualResidueFrameOpen C E i)
    (hj : C.embedding ⁻¹ᵁ V ≤ actualResidueFrameOpen C E j)
    (ha : V ≤ ArithCoh.Projective.standardOpen (NumberField.RingOfIntegers K) C.dimension i.2.1)
    (hb : V ≤ ArithCoh.Projective.standardOpen (NumberField.RingOfIntegers K) C.dimension j.2.1) :
    lineTransition (actualResidueAmbientCoordinates C E i) (actualResidueAmbientCoordinates C E j)
      (C.embedding ⁻¹ᵁ V) hi hj =
      C.embedding.app V (resO (le_inf ha hb)
        ((ArithCoh.Projective.coordinatePowerCocycle (NumberField.RingOfIntegers K) C.dimension
          (-((C.dimension : ℤ)+1))).transition i.2.1 j.2.1)) := by
  have h := residuePullbackChartTransition C.embedding
    (ArithCoh.Projective.coordinatePowerCocycle (NumberField.RingOfIntegers K) C.dimension
      (-((C.dimension : ℤ)+1))) i.2.1 j.2.1 ha hb
  rw [chartSections_transition _ i.2.1 j.2.1 (le_inf ha hb),LinearEquiv.apply_symm_apply,mul_one] at h
  exact h

end ArithCoh.Faltings.RiemannRochConstruction.FrameTransport
