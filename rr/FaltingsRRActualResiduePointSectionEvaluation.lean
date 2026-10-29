import FaltingsRRActualResidueSupportFramePoint

/-! SAME actual point-fibre coordinate of an original residue section.
Immediate final consumer: actual tau(coefficient/J),SAME-e residue pairing and
native finite norm in intrinsic arithmetic-surface Faltings--RR. Only private
canonical pullback-unit/point-coordinate bodies are reused;no evaluation,
fibre or metric compatibility premise is supplied to actual endpoints. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace NumberField
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
namespace ResiduePointSectionEvaluation
section Composition
universe u
variable {X Y Z : Scheme.{u}}
private theorem originalPullbackComp_unit (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app M ≫
      (Scheme.Modules.pushforward (f ≫ g)).map
        ((Scheme.Modules.pullbackComp f g).inv.app M) =
      (Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M ≫
        (Scheme.Modules.pushforward g).map
          ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
            ((Scheme.Modules.pullback g).obj M)) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app
          ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)) := by
  have h := CategoryTheory.unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp
      (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g))
    (Scheme.Modules.pullbackComp f g).inv M
  simpa only [Scheme.Modules.conjugateEquiv_pullbackComp_inv,
    Adjunction.comp_unit_app, Functor.comp_obj, Category.assoc] using h.symm

private theorem originalRestrictPullback_unit_inv (j : X ⟶ Y) [IsOpenImmersion j]
    (M : Y.Modules) :
    (Scheme.Modules.pullbackPushforwardAdjunction j).unit.app M ≫
      (Scheme.Modules.pushforward j).map
        ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app M) =
      (Scheme.Modules.restrictAdjunction j).unit.app M :=
  Adjunction.unit_leftAdjointUniq_hom_app
    (Scheme.Modules.pullbackPushforwardAdjunction j) (Scheme.Modules.restrictAdjunction j) M


end Composition
section LocalFrame
variable {X Y T : Scheme.{0}} (f : T ⟶ Y) (j : Y ⟶ X)
  [IsOpenImmersion j] (F : X.Modules)
  (e : F.restrict j ≅ SheafOfModules.unit Y.ringCatSheaf)
private theorem localFramePullback_unit :
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ j)).unit.app F ≫
      (Scheme.Modules.pushforward (f ≫ j)).map
        ((Scheme.Modules.pullbackComp f j).inv.app F ≫
          (Scheme.Modules.pullback f).map
            ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app F ≫ e.hom) ≫
          (pullbackUnitIso f).hom) =
    (Scheme.Modules.restrictAdjunction j).unit.app F ≫
      (Scheme.Modules.pushforward j).map
        (e.hom ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) ≫
      (Scheme.Modules.pushforwardComp f j).hom.app
        (SheafOfModules.unit T.ringCatSheaf) := by
  let a := (Scheme.Modules.restrictFunctorIsoPullback j).inv.app F ≫ e.hom
  let b := (Scheme.Modules.pullback f).map a ≫ (pullbackUnitIso f).hom
  have hf :
      (Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
          ((Scheme.Modules.pullback j).obj F) ≫
        (Scheme.Modules.pushforward f).map b =
      a ≫ SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
    change (Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _
      ((Scheme.Modules.pullback f).map a ≫ (pullbackUnitIso f).hom) = _
    rw [Adjunction.homEquiv_naturality_left]
    congr 1
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
      f.toRingCatSheafHom
  change _ ≫ (Scheme.Modules.pushforward (f ≫ j)).map
    ((Scheme.Modules.pullbackComp f j).inv.app F ≫ b) = _
  rw [Functor.map_comp, ← Category.assoc,
    originalPullbackComp_unit]
  rw [Category.assoc, Category.assoc,
    ← (Scheme.Modules.pushforwardComp f j).hom.naturality b]
  change _ ≫ (_ ≫ (Scheme.Modules.pushforward j).map
    ((Scheme.Modules.pushforward f).map b) ≫ _) = _
  rw [← Category.assoc
    ((Scheme.Modules.pushforward j).map
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        ((Scheme.Modules.pullback j).obj F)))
    ((Scheme.Modules.pushforward j).map ((Scheme.Modules.pushforward f).map b))
    ((Scheme.Modules.pushforwardComp f j).hom.app _),
    ← Functor.map_comp, hf]
  dsimp only [a]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Category.assoc
    ((Scheme.Modules.pullbackPushforwardAdjunction j).unit.app F)
    ((Scheme.Modules.pushforward j).map
      ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app F)),
    originalRestrictPullback_unit_inv]


private theorem localFramePullback_unit_section (V : X.Opens) (s : Γ(F,V)) :
    ((Scheme.Modules.pullbackComp f j).inv.app F ≫
        (Scheme.Modules.pullback f).map
          ((Scheme.Modules.restrictFunctorIsoPullback j).inv.app F ≫ e.hom) ≫
      (pullbackUnitIso f).hom).app ((f ≫ j) ⁻¹ᵁ V)
      (((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ j)).unit.app F).app V s) =
    f.app (j ⁻¹ᵁ V)
      (e.hom.app (j ⁻¹ᵁ V)
        (F.presheaf.map (homOfLE (j.image_preimage_le V)).op s)) := by
  exact congrArg
    (fun q : F ⟶ (Scheme.Modules.pushforward (f ≫ j)).obj
      (SheafOfModules.unit T.ringCatSheaf) => q.app V s)
    (localFramePullback_unit f j F e)
end LocalFrame

private def pointUnitIso :
    (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj
      (SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf) ≅ ModuleCat.of ℂ ℂ :=
  (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
      (tildeSelf (R := CommRingCat.of ℂ)).symm ≪≫
    ((tilde.toTildeΓNatIso (R := CommRingCat.of ℂ)).app (ModuleCat.of ℂ ℂ)).symm

private theorem pointUnitIso_hom_apply (s : Γ(Spec (CommRingCat.of ℂ),⊤)) :
    pointUnitIso.hom s = (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv s := by
  apply (ConcreteCategory.bijective_of_isIso
    (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).hom).1
  calc
    _ = pointUnitIso.inv (pointUnitIso.hom s) := rfl
    _ = s := pointUnitIso.toLinearEquiv.symm_apply_apply s
    _ = _ := (ConcreteCategory.congr_hom
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv_hom_id s).symm

section Point
variable {X : Scheme.{0}} (F : X.Modules) (p : Spec (CommRingCat.of ℂ) ⟶ X)
  (U : X.Opens) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
  (hp : pU ≫ U.ι = p)
  (e : F.restrict U.ι ≅ SheafOfModules.unit U.toScheme.ringCatSheaf)

private def pointFrameIso : (Scheme.Modules.pullback p).obj F ≅
    SheafOfModules.unit (Spec (CommRingCat.of ℂ)).ringCatSheaf :=
  (Scheme.Modules.pullbackCongr hp.symm).app F ≪≫
    (Scheme.Modules.pullbackComp pU U.ι).symm.app F ≪≫
    (Scheme.Modules.pullback pU).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback U.ι).symm.app F ≪≫ e) ≪≫ pullbackUnitIso pU

private def pointCoordinate :=
  ((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).mapIso
    (pointFrameIso F p U pU hp e) ≪≫ pointUnitIso).toLinearEquiv

private def pointSection (hr : Set.range p ⊆ (U : Set X)) (s : Γ(F,U)) :
    (moduleSpecΓFunctor (R := CommRingCat.of ℂ)).obj ((Scheme.Modules.pullback p).obj F) :=
  ((Scheme.Modules.pullback p).obj F).presheaf.map
    (homOfLE (show ⊤ ≤ p ⁻¹ᵁ U from fun x _ => hr ⟨x,rfl⟩)).op
    (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app U s)

private def pointSectionScalar (s : Γ(F,U)) : ℂ :=
  (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
    ((Spec (CommRingCat.of ℂ)).presheaf.map
      (homOfLE (show ⊤ ≤ (pU ≫ U.ι) ⁻¹ᵁ U from fun x _ => (pU x).2)).op
      (pU.app (U.ι ⁻¹ᵁ U) (e.hom.app (U.ι ⁻¹ᵁ U)
        (F.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op s))))

private theorem pointCoordinate_section (hr : Set.range p ⊆ (U : Set X)) (s : Γ(F,U)) :
    pointCoordinate F p U pU hp e (pointSection F p U hr s) =
      pointSectionScalar F U pU e s := by
  subst p
  let q := pU ≫ U.ι
  let a := pointFrameIso F q U pU rfl e
  let η := (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app F
  let ht : ⊤ ≤ q ⁻¹ᵁ U := fun x _ => hr ⟨x,rfl⟩
  have hn := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf a.hom).naturality (homOfLE ht).op) (η.app U s)
  have hu : a.hom.app (q ⁻¹ᵁ U) (η.app U s) =
      pU.app (U.ι ⁻¹ᵁ U) (e.hom.app (U.ι ⁻¹ᵁ U)
        (F.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op s)) := by
    simpa only [a,pointFrameIso,Scheme.Modules.pullbackCongr,Iso.trans_hom,
      Iso.app_hom,Iso.symm_hom,Functor.mapIso_hom,eqToIso.hom,eqToHom_refl,
      Category.id_comp] using localFramePullback_unit_section pU U.ι F e U s
  change pointUnitIso.hom (a.hom.app ⊤
    (((Scheme.Modules.pullback q).obj F).presheaf.map (homOfLE ht).op (η.app U s))) = _
  rw [show a.hom.app ⊤
      (((Scheme.Modules.pullback q).obj F).presheaf.map (homOfLE ht).op (η.app U s)) = _ from hn]
  change pointUnitIso.hom ((Spec (CommRingCat.of ℂ)).presheaf.map
    (homOfLE ht).op (a.hom.app (q ⁻¹ᵁ U) (η.app U s))) = _
  rw [hu,pointUnitIso_hom_apply]
  rfl
private theorem pointSectionScalar_of_unit (s : Γ(F,U))
    (hs : e.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (1 : Γ(U.toScheme,⊤))) : pointSectionScalar F U pU e s = 1 := by
  let W := U.ι ⁻¹ᵁ U
  let w : Γ(F.restrict U.ι,⊤) := F.presheaf.map (eqToHom U.ι_image_top).op s
  have hr : (F.restrict U.ι).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op w =
      F.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op s := by
    change F.presheaf.map ((U.ι.opensFunctor.map (homOfLE (le_top : W ≤ ⊤))).op)
      (F.presheaf.map (eqToHom U.ι_image_top).op s) = _
    rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
    congr 1
  have hn := PresheafOfModules.naturality_apply e.hom.val
    (homOfLE (le_top : W ≤ ⊤)).op w
  change e.hom.app W ((F.restrict U.ι).presheaf.map (homOfLE (le_top : W ≤ ⊤)).op w) =
    U.toScheme.presheaf.map (homOfLE (le_top : W ≤ ⊤)).op (e.hom.app ⊤ w) at hn
  rw [hr,show e.hom.app ⊤ w = (1 : Γ(U.toScheme,⊤)) from hs] at hn
  have hc : e.hom.app W (F.presheaf.map (homOfLE (U.ι.image_preimage_le U)).op s) =
      (1 : Γ(U.toScheme,W)) := by
    simpa only [map_one] using hn
  unfold pointSectionScalar
  rw [hc,map_one,map_one,map_one]

end Point
end ResiduePointSectionEvaluation

local elab "actualPullbackFrameUnit%" : term => do
  let env ← Lean.getEnv
  for owner in [`rr.FaltingsRRActualResidueFrameTransport,`FaltingsRRActualResidueFrameTransport] do
    let n := Lean.mkPrivateNameCore owner
      `ArithCoh.Faltings.RiemannRochConstruction.FrameTransport.residuePullbackLocalFrameUnit
    if env.contains n then return ← Lean.Elab.Term.elabTerm (Lean.mkIdent n) none
  Lean.throwError "missing source-bound actual original frame-unit producer"

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
/-- The SAME original residue unit,transported by actual E-pullback adjunction. -/
def actualHorizontalResidueRestrictionRawGenerator (k : actualResidueFrameIndex C) :=
  (((Scheme.Modules.pullbackPushforwardAdjunction E.ι).unit.app
    (actualHorizontalResidueLine C E)).app (actualResidueFrameOpen C E k))
      (((actualHorizontalResidueCoordinates C E k).e (actualResidueFrameOpen C E k) le_rfl).symm 1)

omit [IsIntegral E.D] in
/-- The actual pulled residue frame sends SAME raw generator to one,at the
SHEAF restriction map level before taking its point fibre. -/
theorem actualHorizontalResidueRestrictionFrame_raw_unit (k : actualResidueFrameIndex C) :
    (actualHorizontalResidueRestrictionFrame C E k).hom.app ⊤
      ((actualHorizontalResidueRestriction C E).presheaf.map
        (eqToHom (E.ι ⁻¹ᵁ actualResidueFrameOpen C E k).ι_image_top).op
        (actualHorizontalResidueRestrictionRawGenerator C E k)) =
      (1 : Γ((E.ι ⁻¹ᵁ actualResidueFrameOpen C E k).toScheme,⊤)) := by
  unfold actualHorizontalResidueRestrictionRawGenerator actualHorizontalResidueRestrictionFrame
    actualHorizontalResidueRestriction
  rw [actualPullbackFrameUnit%,FrameTransport.actualHorizontalResidueFrame_unit]
  exact ((E.ι ∣_ actualResidueFrameOpen C E k).app ⊤).hom.map_one

variable (k : actualResidueFrameIndex C)
    (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
    (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ)

/-- The actual original local section enters its genuine point pullback by
its OWN pullback-adjunction unit. -/
def actualHorizontalResidueLocalPointSection
    (s : Γ(actualHorizontalResidueRestriction C E,E.ι ⁻¹ᵁ actualResidueFrameOpen C E k)) :
    actualHorizontalResiduePointFibre C E σ i := by
  let U := E.ι ⁻¹ᵁ actualResidueFrameOpen C E k
  letI : Nonempty U := actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
  exact ResiduePointSectionEvaluation.pointSection (actualHorizontalResidueRestriction C E)
    (actualHorizontalResidueDivisorPoint C E σ i) U
    (actualHorizontalResidueDivisorPoint_range_open C E σ i U) s

/-- The scalar uses actual original frame morphism and actual point map,
not a separately supplied evaluation or residue compatibility scalar. -/
def actualHorizontalResidueLocalPointSectionScalar
    (s : Γ(actualHorizontalResidueRestriction C E,E.ι ⁻¹ᵁ actualResidueFrameOpen C E k)) : ℂ := by
  let U := E.ι ⁻¹ᵁ actualResidueFrameOpen C E k
  letI : Nonempty U := actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
  exact ResiduePointSectionEvaluation.pointSectionScalar (actualHorizontalResidueRestriction C E) U
    (actualHorizontalResidueDivisorPointLift C E σ i U)
    (actualHorizontalResidueRestrictionFrame C E k) s

/-- SAME actual geometric fibre/section/frame map computes the original
scheme coefficient evaluation. This is a theorem,not a compatibility input. -/
theorem actualHorizontalResiduePointFibreCoordinate_section
    (s : Γ(actualHorizontalResidueRestriction C E,E.ι ⁻¹ᵁ actualResidueFrameOpen C E k)) :
    actualHorizontalResiduePointFibreCoordinate C E k V hV σ i
      (actualHorizontalResidueLocalPointSection C E k V hV σ i s) =
      actualHorizontalResidueLocalPointSectionScalar C E k V hV σ i s := by
  let U := E.ι ⁻¹ᵁ actualResidueFrameOpen C E k
  letI : Nonempty U := actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
  exact ResiduePointSectionEvaluation.pointCoordinate_section (actualHorizontalResidueRestriction C E)
    (actualHorizontalResidueDivisorPoint C E σ i) U
    (actualHorizontalResidueDivisorPointLift C E σ i U)
    (actualHorizontalResidueDivisorPointLift_fac C E σ i U)
    (actualHorizontalResidueRestrictionFrame C E k)
    (actualHorizontalResidueDivisorPoint_range_open C E σ i U) s

/-- The SAME original raw residue generator has coordinate one in the ACTUAL
point pullback;no point/frame/scalar compatibility assumption. -/
theorem actualHorizontalResiduePointFibreCoordinate_raw_generator :
    actualHorizontalResiduePointFibreCoordinate C E k V hV σ i
      (actualHorizontalResidueLocalPointSection C E k V hV σ i
        (actualHorizontalResidueRestrictionRawGenerator C E k)) = 1 := by
  rw [actualHorizontalResiduePointFibreCoordinate_section]
  let U := E.ι ⁻¹ᵁ actualResidueFrameOpen C E k
  letI : Nonempty U := actualHorizontalResidueRestrictionFrame_nonempty C E k V hV
  exact ResiduePointSectionEvaluation.pointSectionScalar_of_unit
    (actualHorizontalResidueRestriction C E) U
    (actualHorizontalResidueDivisorPointLift C E σ i U)
    (actualHorizontalResidueRestrictionFrame C E k)
    (actualHorizontalResidueRestrictionRawGenerator C E k)
    (actualHorizontalResidueRestrictionFrame_raw_unit C E k)

end ArithCoh.Faltings.RiemannRochConstruction
