import GateASourceLineNodePullback

/-! UNVERIFIED SOURCE. Generalize the actual Oka adjunction/descent proof to
LRS targets, because the original formal chain is not a Scheme. No source
Pic/marking identity and no scalar power hypothesis are inserted here. -/
noncomputable section
open CategoryTheory Limits TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.LocallyRingedSpace
universe u
namespace Iut.SourceFaithful.GateASourceLineTwistPullback
variable {X Y : LocallyRingedSpace.{u}} (f : Y ⟶ X)
  {ι : Type} {U : ι → Opens X.toPresheafedSpace}
local notation "Γᵧ(" W ")" => Y.presheaf.obj (op W)
local macro:80 x:term:80 " |ₒ " W:term:81 : term =>
  `(TopCat.Presheaf.restrictOpen $x $W (by order))
local macro:80 x:term:80 " |ₘ " W:term:81 : term =>
  `(modRes $x $W (by order))
abbrev sourcePreimage (V : Opens X.toPresheafedSpace) : Opens Y.toPresheafedSpace := (Opens.map f.base).obj V
lemma sourcePreimage_inf (V W : Opens X.toPresheafedSpace) :
    sourcePreimage f (V ⊓ W) = sourcePreimage f V ⊓ sourcePreimage f W := rfl
abbrev sourceSection {V : Opens X.toPresheafedSpace} (x : X.presheaf.obj (op V)) :
    Y.presheaf.obj (op (sourcePreimage f V)) :=
  (f.c.app (op V)).hom x
lemma sourceSection_res {V W : Opens X.toPresheafedSpace} (h : W ≤ V)
    (x : X.presheaf.obj (op V)) :
    sourceSection f (TopCat.Presheaf.restrictOpen (F := X.presheaf) x W h) =
      TopCat.Presheaf.restrictOpen (F := Y.presheaf) (sourceSection f x) (sourcePreimage f W)
        ((Opens.map f.base).monotone h) := by
  simp only [TopCat.Presheaf.restrictOpen, TopCat.Presheaf.restrict, sourceSection]
  exact congr($(f.c.naturality (homOfLE h).op).hom x)

/-- Actual inverse-image transitions on the actual inverse-image open cover. -/
def cocycleComap (c : ModCocycle U) : ModCocycle (fun i ↦ sourcePreimage f (U i)) where
  g i j := sourceSection f (c.g i j)
  self i := by change sourceSection f (c.g i i) = 1; rw [c.self]; exact map_one _
  mul i j k := by
    have hc := congrArg (fun x ↦ sourceSection f x) (c.mul i j k)
    simp only [map_mul, sourceSection_res, sourcePreimage_inf] at hc
    convert! hc using 1

lemma cocycleComap_inv (c : ModCocycle U) :
    cocycleComap f c⁻¹ = (cocycleComap f c)⁻¹ :=
  ModCocycle.ext fun i j ↦ sourceSection_res f _ (c.g j i)
lemma preim_cover (hU : ⨆ i, U i = ⊤) : ⨆ i, sourcePreimage f (U i) = ⊤ := by
  apply eq_top_iff.2
  intro y _
  have hy : f.base y ∈ (⨆ i, U i) := by rw [hU]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 hy
  exact Opens.mem_iSup.2 ⟨i, hi⟩

variable (c : ModCocycle U) (N : SheafOfModules.{u} Y.ringSheaf)
/-- The map `f_* (N ⊗ L_{f^♯ c}) ⟶ (f_* N) ⊗ L_c`, the identity on components. -/
noncomputable def pushforwardModTwistHom :
    ((SheafOfModules.pushforward f.toRingSheafHom).obj (modTwist N (cocycleComap f c))) ⟶ modTwist ((SheafOfModules.pushforward f.toRingSheafHom).obj N) c :=
  modHomMk (fun V ↦
    { toFun s := modTwistMk (W := V) (c := c)
        (N := ((SheafOfModules.pushforward f.toRingSheafHom).obj N))
        (fun i ↦ modTwistComp (W := sourcePreimage f V) s i) fun i j ↦ by
          refine (modTwistComp_compat (W := sourcePreimage f V) s i j).trans ?_
          congr 1
          exact (sourceSection_res f (inf_le_right : V ⊓ (U i ⊓ U j) ≤ U i ⊓ U j) (c.g i j)).symm
      map_zero' := rfl
      map_add' _ _ := rfl })
    (fun V r s ↦ modTwist_ext fun i ↦ by
      change (sourceSection f r |ₒ (sourcePreimage f V ⊓ sourcePreimage f (U i))) •
          modTwistComp (W := sourcePreimage f V) s i =
        @HSMul.hSMul Γᵧ(sourcePreimage f V ⊓ sourcePreimage f (U i))
          (N.val.obj (op (sourcePreimage f V ⊓ sourcePreimage f (U i)))) _ _
          (sourceSection f (r |ₒ (V ⊓ U i))) (modTwistComp (W := sourcePreimage f V) s i)
      rw [sourceSection_res]
      rfl)
    (fun _ _ _ _ ↦ rfl)

/-- The map `(f_* N) ⊗ L_c ⟶ f_* (N ⊗ L_{f^♯ c})`, the identity on components. -/
noncomputable def pushforwardModTwistInv :
    modTwist ((SheafOfModules.pushforward f.toRingSheafHom).obj N) c ⟶
      ((SheafOfModules.pushforward f.toRingSheafHom).obj (modTwist N (cocycleComap f c))) :=
  modHomMk (fun V ↦
    { toFun s := modTwistMk (N := N) (W := sourcePreimage f V) (c := cocycleComap f c)
        (fun i ↦ modTwistComp s i) fun i j ↦ by
          refine (modTwistComp_compat s i j).trans ?_
          change @HSMul.hSMul Γᵧ(sourcePreimage f V ⊓ (sourcePreimage f (U i) ⊓ sourcePreimage f (U j)))
              (N.val.obj (op (sourcePreimage f V ⊓ (sourcePreimage f (U i) ⊓ sourcePreimage f (U j))))) _ _
              (sourceSection f (c.g i j |ₒ (V ⊓ (U i ⊓ U j))))
                (modRes (N := N) (modTwistComp s j)
                  (sourcePreimage f V ⊓ (sourcePreimage f (U i) ⊓ sourcePreimage f (U j))) _) = _
          rw [sourceSection_res]
          rfl
      map_zero' := rfl
      map_add' _ _ := rfl })
    (fun V r s ↦ modTwist_ext fun i ↦ by
      change @HSMul.hSMul Γᵧ(sourcePreimage f V ⊓ sourcePreimage f (U i))
          (N.val.obj (op (sourcePreimage f V ⊓ sourcePreimage f (U i)))) _ _
          (sourceSection f (r |ₒ (V ⊓ U i))) (modTwistComp s i) =
        (sourceSection f r |ₒ (sourcePreimage f V ⊓ sourcePreimage f (U i))) • _
      rw [sourceSection_res]
      rfl)
    (fun _ _ _ _ ↦ rfl)

/-- **Twisting commutes with pushforward**: `f_* (N ⊗ L_{f^♯ c}) ≅ (f_* N) ⊗ L_c`, the identity
on components. -/
noncomputable def pushforwardModTwistIso :
    ((SheafOfModules.pushforward f.toRingSheafHom).obj (modTwist N (cocycleComap f c))) ≅ modTwist ((SheafOfModules.pushforward f.toRingSheafHom).obj N) c :=
  modIsoMk (pushforwardModTwistHom f c N) (pushforwardModTwistInv f c N)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- `f_* (N ⊗ L_{f^♯ c}) ≅ (f_* N) ⊗ L_c`, naturally in `N`. -/
noncomputable def modTwistFunctorPushforwardIso :
    modTwistFunctor (cocycleComap f c) ⋙ SheafOfModules.pushforward f.toRingSheafHom ≅
      SheafOfModules.pushforward f.toRingSheafHom ⋙ modTwistFunctor c :=
  NatIso.ofComponents (fun N ↦ pushforwardModTwistIso f c N) fun _ ↦
    modHom_ext fun _ _ ↦ rfl


variable (hU : ⨆ i, U i = ⊤)
/-- The actual LRS-to-LRS sheaf pullback-of-twist isomorphism, obtained
from the explicit mutually inverse descended module maps above. -/
def pullbackModulesTwistIso :
    modTwistFunctor c ⋙ f.pullbackModules ≅
      f.pullbackModules ⋙ modTwistFunctor (cocycleComap f c) :=
  Adjunction.leftAdjointUniq
    ((modTwistEquivalence c hU).toAdjunction.comp f.pullbackModulesAdj)
    ((f.pullbackModulesAdj.comp
      (modTwistEquivalence (cocycleComap f c) (preim_cover f hU)).toAdjunction).ofNatIsoRight
      (Functor.isoWhiskerRight (modTwistFunctorCongr (cocycleComap_inv f c).symm) _ ≪≫
        modTwistFunctorPushforwardIso f c⁻¹))

/-- Immediate original consumer: actual pullback of the constructed SAME
quadratic line is the unit twist by the actual pulled-back transitions.
The next comparison is with tensor exponent m/n, not with prescribed L_n. -/
def actualPullbackQuadratic (D : Iut.InitialThetaData.{u})
    (w : NumberField.FinitePlace D.Kt) (htwo : Iut.TwoTorsionRational D)
    (hw : Iut.IsBadK D w) (n m : ℕ+) (h : (n : ℕ) ∣ m) :=
  let T := GateASourceConstTower.Actual.actualTower D w htwo hw
  let f := GateASourceLineNodePullback.sourceLevel D w htwo hw n m h
  let c := GateASourceEtaLevelLine.divisorCocycle (T.R n) (T.I n) (T.q n) (T.q_mem n)
  ((pullbackModulesTwistIso f c
    (GateASourceEtaLevelLine.nodeOpen_cover (T.R n) (T.I n) (T.q n) (T.q_mem n))).app
      (SheafOfModules.unit (GateASourceLineNodePullback.sourceChain D w htwo hw n).ringSheaf)) ≪≫
    (modTwistFunctor (cocycleComap f c)).mapIso f.pullbackModulesUnitIso

end Iut.SourceFaithful.GateASourceLineTwistPullback
#print axioms Iut.SourceFaithful.GateASourceLineTwistPullback.cocycleComap
#print axioms Iut.SourceFaithful.GateASourceLineTwistPullback.pushforwardModTwistIso
#print axioms Iut.SourceFaithful.GateASourceLineTwistPullback.pullbackModulesTwistIso

#print axioms Iut.SourceFaithful.GateASourceLineTwistPullback.actualPullbackQuadratic
