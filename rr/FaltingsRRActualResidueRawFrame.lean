import FaltingsRRActualResidueFrame

/-! SAME original normal/PN raw omegaAdj generator. Immediate consumer:
accepted J·e(raw beta)=dt normalization,then actual Archimedean residue/trace
comparison in intrinsic arithmetic-surface Faltings--RR. Narrow private
normalization-body reuse;no raw-frame equality,sign or scalar premise. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace ResidueRawFrameNormalization
section Free
variable {C : Type} [Category.{0} C] {J : GrothendieckTopology C}
  (R : Sheaf J RingCat.{0})
  [HasWeakSheafify J AddCommGrpCat.{0}] [J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  [J.HasSheafCompose (forget₂ RingCat.{0} AddCommGrpCat.{0})]
local instance : HasFiniteBiproducts (SheafOfModules.{0} R) :=
  HasFiniteBiproducts.of_hasFiniteProducts

private lemma ιFree_freeSheafProjection (n : ℕ) (b j : Fin n) :
    SheafOfModules.ιFree b ≫ freeSheafProjection R n j =
      if b = j then 𝟙 (SheafOfModules.unit R) else 0 := by
  classical
  let f := fun _ : Fin n => SheafOfModules.unit R
  change Sigma.ι f b ≫ ((biproduct.isoCoproduct f).inv ≫
    (biproduct.isoProduct f).hom) ≫ Pi.π f j = _
  simp only [biproduct.isoCoproduct_inv, biproduct.isoProduct_hom,
    Category.assoc, Pi.lift_π, Sigma.ι_desc_assoc]
  simpa using biproduct.ι_π f b j

private lemma freeSheafEvaluationIso_ιFree (n : ℕ) (b : Fin n) (Q : Cᵒᵖ) :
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
  rw [he, ιFree_freeSheafProjection]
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

private lemma overEquivInverseUnit_hom_one (Q : (Over U)ᵒᵖ) :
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
private theorem moduleRankFrameOfRestrictionIso_generator {n : ℕ}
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
      (E.inverse.map (SheafOfModules.ιFree b)).val.app Q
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
  have hp : E.inverse.map (SheafOfModules.ιFree b) ≫ p.hom =
      (U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).hom ≫
        SheafOfModules.ιFree b := by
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
      ((E.inverse.map (SheafOfModules.ιFree b)).val.app Q (1 : Γ(U.toScheme, V))) =
      (SheafOfModules.ιFree (R := X.ringCatSheaf.over U) b).val.app Q
        ((U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf).hom.val.app Q
          (1 : Γ(U.toScheme, V))) at hp'
    rw [overEquivInverseUnit_hom_one] at hp'
    exact hp'
  change (freeSheafEvaluationIso (X.ringCatSheaf.over U) n Q).hom
    ((overFreeIsoOfRestrictIso t).hom.val.app Q s) = _
  rw [hgen]
  exact freeSheafEvaluationIso_ιFree (X.ringCatSheaf.over U) n b Q


private theorem serreFreeOneIso_inv (S : Scheme.{0}) :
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
private theorem serreLineCoordinates_generator {X : Scheme.{0}} {F : X.Modules}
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
    rw [h, serreFreeOneIso_inv]
    rfl
  have hg := moduleRankFrameOfRestrictionIso_generator
    (t ≪≫ (freeOneIso U.toScheme.ringCatSheaf).symm) (0 : Fin 1) s hf
  change (moduleRankFrameOfRestrictionIso
    (t ≪≫ (freeOneIso U.toScheme.ringCatSheaf).symm)).e U le_rfl s 0 = 1
  exact (congrFun hg 0).trans (Pi.single_eq_same _ _)


section Chart
variable {X : Scheme.{0}} {ι : Type} {U : ι → X.Opens} (g : ChartCocycle U)
private theorem serreChartRestrictIso_generator (a : ι) :
    (chartRestrictIso g a).hom.app ⊤
        ((chartModule U g).presheaf.map (eqToHom (U a).ι_image_top).op
          ((chartSections g a le_rfl).symm 1)) =
      (1 : Γ((U a).toScheme, ⊤)) := by
  change ((U a).ι.appIso ⊤).hom
    (chartSections g a ((U a).ι_image_le ⊤)
      (chartRes (U a).ι_image_top.le ((chartSections g a le_rfl).symm 1))) = 1
  rw [chartSections_res g a (le_refl (U a)) (U a).ι_image_top.le,
    LinearEquiv.apply_symm_apply, map_one, map_one]


private theorem chartFrame_e_generator (j : ι) (W : X.Opens) (hW : W ≤ U j) :
    (lineCoordinatesOfRestrictionIso (chartRestrictIso g j)).e W hW
      ((chartSections g j hW).symm 1) = 1 := by
  let A := lineCoordinatesOfRestrictionIso (chartRestrictIso g j)
  let s := (chartSections g j le_rfl).symm 1
  have hs : A.e (U j) le_rfl s = 1 :=
    serreLineCoordinates_generator _ _ (serreChartRestrictIso_generator g j)
  have hr : (chartModule U g).presheaf.map (homOfLE hW).op s =
      (chartSections g j hW).symm 1 := by
    apply (chartSections g j hW).injective
    change chartSections g j hW (chartRes hW s) = _
    rw [chartSections_res g j le_rfl hW]
    simp only [s,LinearEquiv.apply_symm_apply,map_one]
  have hc := A.res (U j) W le_rfl hW s
  rw [hs,map_one,hr] at hc
  exact hc
end Chart
end ResidueRawFrameNormalization
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : ArithCoh.DRR.Divisor.RelEffCartierDivisor C.f)

/-- The literal original normal-cocycle generator tensored with the SAME
pulled PNTwist generator,restricted to the genuine residue frame open. -/
def actualResidueOmegaRawGenerator (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) : Γ(omegaAdj C,W) :=
  sheafTensorSection (arithmeticNormalDeterminant C) (arithmeticAmbientCanonical C) W
    (((chartSections (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C))
      k.1 ((hW.trans inf_le_left).trans inf_le_left)).symm 1) ⊗ₜ[Γ(C.X,W)]
      (((actualResidueAmbientCoordinates C E k).e W hW).symm 1))

/-- Genuine frame normalization,not a scalar equality input. -/
theorem actualResidueOmegaCoordinates_raw_generator (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    (actualResidueOmegaCoordinates C E k).e W hW
      (actualResidueOmegaRawGenerator C E k W hW) = 1 := by
  change tensorLineCoordinate (actualResidueFrameOpen C E)
    (actualResidueNormalCoordinates C E) (actualResidueAmbientCoordinates C E)
    (actualResidueFrameOpen_covers C E) k W hW _ = 1
  unfold actualResidueOmegaRawGenerator
  rw [tensorLineCoordinate_tmul]
  change (lineCoordinatesOfRestrictionIso
    (chartRestrictIso (normalDeterminantCocycle (conormalCover C) (conormalCoordinates C)) k.1)).e
      W ((hW.trans inf_le_left).trans inf_le_left) _ * _ = 1
  rw [ResidueRawFrameNormalization.chartFrame_e_generator,LinearEquiv.apply_symm_apply,mul_one]

/-- The original residue omega unit is EXACTLY this raw normal/PN tensor;
there is no hidden transition unit or quotient-first sign change. -/
theorem actualResidueOmegaCoordinates_symm_one_raw (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) :
    ((actualResidueOmegaCoordinates C E k).e W hW).symm 1 =
      actualResidueOmegaRawGenerator C E k W hW := by
  apply ((actualResidueOmegaCoordinates C E k).e W hW).injective
  rw [LinearEquiv.apply_symm_apply,actualResidueOmegaCoordinates_raw_generator]

/-- Every actual omegaAdj section is its coordinate times this SAME raw
normal/PN generator;this determines the entire frame map. -/
theorem actualResidueOmegaCoordinates_eq_smul_raw (k : actualResidueFrameIndex C)
    (W : C.X.Opens) (hW : W ≤ actualResidueFrameOpen C E k) (s : Γ(omegaAdj C,W)) :
    s = (actualResidueOmegaCoordinates C E k).e W hW s •
      actualResidueOmegaRawGenerator C E k W hW := by
  apply ((actualResidueOmegaCoordinates C E k).e W hW).injective
  rw [map_smul,actualResidueOmegaCoordinates_raw_generator,smul_eq_mul,mul_one]

end ArithCoh.Faltings.RiemannRochConstruction
