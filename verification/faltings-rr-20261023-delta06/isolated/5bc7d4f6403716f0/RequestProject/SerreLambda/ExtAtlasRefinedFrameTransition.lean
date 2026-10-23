module

public import RequestProject.SerreLambda.ExtAtlasFrameRestriction
public import RequestProject.SerreLambda.ExtAtlasExtCoordinates

/-! Actual refined Ext frames and multiplication by their Yoneda transition.
The exterior-adapter reversal remains in each module frame and cancels only
in the proved change-of-frame equation. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ExtEquationChange

section Scalar

/-- A global section, with its genuine restrictions to every open. -/
def unitTopSection (S : Scheme.{0}) (s : Γ(S, ⊤)) :
    (SheafOfModules.unit S.ringCatSheaf).sections :=
  PresheafOfModules.sectionsMk
    (fun W => S.presheaf.map (homOfLE (show W.unop ≤ ⊤ from le_top)).op s)
    (by
      intro W W' f
      change S.presheaf.map f
        (S.presheaf.map (homOfLE (show W.unop ≤ ⊤ from le_top)).op s) = _
      rw [← CommRingCat.comp_apply, ← S.presheaf.map_comp]
      rfl)

/-- Genuine multiplication by a global section of the structure sheaf. -/
def unitGlobalSectionMul (S : Scheme.{0}) (s : Γ(S, ⊤)) :
    SheafOfModules.unit S.ringCatSheaf ⟶ SheafOfModules.unit S.ringCatSheaf :=
  (SheafOfModules.unit S.ringCatSheaf).unitHomEquiv.symm (unitTopSection S s)

theorem unitGlobalSectionMul_one (S : Scheme.{0}) (s : Γ(S, ⊤)) (W : S.Opens) :
    (unitGlobalSectionMul S s).val.app (op W) (1 : Γ(S, W)) =
      S.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op s := by
  have h := congrArg (fun t => t.val (op W))
    ((SheafOfModules.unit S.ringCatSheaf).unitHomEquiv.apply_symm_apply
      (unitTopSection S s))
  exact h

/-- The scalar morphism acts by multiplication on every actual open. -/
theorem unitGlobalSectionMul_apply (S : Scheme.{0}) (s : Γ(S, ⊤))
    (W : S.Opens) (x : Γ(S, W)) :
    (unitGlobalSectionMul S s).val.app (op W) x =
      S.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op s * x := by
  have h := ((unitGlobalSectionMul S s).val.app (op W)).hom.map_smul x (1 : Γ(S, W))
  simpa only [smul_eq_mul, mul_one, unitGlobalSectionMul_one, mul_comm] using h

/-- The top component is multiplication by the supplied global section. -/
theorem unitGlobalSectionMul_top (S : Scheme.{0}) (s x : Γ(S, ⊤)) :
    (unitGlobalSectionMul S s).val.app (op ⊤) x = s * x := by
  simpa using unitGlobalSectionMul_apply S s ⊤ x

/-- Maps from the structure module are determined by their top unit value. -/
theorem unitHom_eq_of_top_one {S : Scheme.{0}} {M : S.Modules}
    (f g : SheafOfModules.unit S.ringCatSheaf ⟶ M)
    (h : f.val.app (op ⊤) (1 : Γ(S, ⊤)) = g.val.app (op ⊤) (1 : Γ(S, ⊤))) :
    f = g := by
  apply M.unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro W
  have hf := (M.unitHomEquiv f).property
    (homOfLE (show W.unop ≤ ⊤ from le_top)).op
  have hg := (M.unitHomEquiv g).property
    (homOfLE (show W.unop ≤ ⊤ from le_top)).op
  rw [← hf, ← hg]
  exact congrArg (M.val.map (homOfLE (show W.unop ≤ ⊤ from le_top)).op) h

/-- Coefficient multiplication before applying tilde. -/
def scalarModuleMul {R : CommRingCat.{0}} (r : R) :
    ModuleCat.of R R ⟶ ModuleCat.of R R :=
  ModuleCat.ofHom (LinearMap.mulLeft R r)

/-- Canonical transport of coefficient multiplication through tilde and pullback. -/
def pullbackTildeScalarMul {R : CommRingCat.{0}} {S : Scheme.{0}}
    (f : S ⟶ Spec R) (r : R) :
    SheafOfModules.unit S.ringCatSheaf ⟶ SheafOfModules.unit S.ringCatSheaf :=
  (pullbackUnitIso f).inv ≫
    (Scheme.Modules.pullback f).map (tilde.map (scalarModuleMul r)) ≫
      (pullbackUnitIso f).hom

/-- The canonical pullback unit has the actual structure-sheaf coefficient. -/
theorem pullbackUnitIso_unit_top {S T : Scheme.{0}} (f : S ⟶ T)
    (s : Γ(T, ⊤)) :
    (pullbackUnitIso f).hom.app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit T.ringCatSheaf)).app ⊤ s) = f.app ⊤ s := by
  have h := SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit
    f.toRingCatSheafHom
  rw [Adjunction.homEquiv_unit] at h
  exact ConcreteCategory.congr_hom
    (congrArg (fun k => Scheme.Modules.Hom.app k (⊤ : T.Opens)) h) s

/-- Tilde carries multiplication of coefficients to its genuine top action. -/
theorem tildeScalarMul_top_one {R : CommRingCat.{0}} (r : R) :
    (tilde.map (scalarModuleMul r)).val.app (op ⊤) (1 : Γ(Spec R, ⊤)) =
      (Scheme.ΓSpecIso R).inv r := by
  have h := ConcreteCategory.congr_hom
    (tilde.toOpen_map_app (scalarModuleMul r) ⊤) (1 : R)
  change (tilde.map (scalarModuleMul r)).val.app (op ⊤)
    (algebraMap R Γ(Spec R, ⊤) 1) = algebraMap R Γ(Spec R, ⊤) (r * 1) at h
  simpa only [map_one, mul_one] using h

/-- The inverse canonical unit carries the top unit to the adjunction unit. -/
theorem pullbackUnitIso_inv_top_one {S T : Scheme.{0}} (f : S ⟶ T) :
    (pullbackUnitIso f).inv.app ⊤ (1 : Γ(S, ⊤)) =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
        (SheafOfModules.unit T.ringCatSheaf)).app ⊤ (1 : Γ(T, ⊤)) := by
  let η := ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
    (SheafOfModules.unit T.ringCatSheaf)).app ⊤
  have hu : (pullbackUnitIso f).hom.app ⊤ (η (1 : Γ(T, ⊤))) = (1 : Γ(S, ⊤)) :=
    (pullbackUnitIso_unit_top f (1 : Γ(T, ⊤))).trans ((f.app ⊤).hom.map_one)
  calc
    _ = (pullbackUnitIso f).inv.app ⊤
        ((pullbackUnitIso f).hom.app ⊤ (η (1 : Γ(T, ⊤)))) :=
      congrArg ((pullbackUnitIso f).inv.app ⊤) hu.symm
    _ = _ := ConcreteCategory.congr_hom
      (congrArg (fun k => Scheme.Modules.Hom.app k (⊤ : S.Opens))
        (pullbackUnitIso f).hom_inv_id) _

/-- Naturality of the genuine pullback adjunction unit on top sections. -/
theorem pullbackMap_unit_top {S T : Scheme.{0}} (f : S ⟶ T)
    {M N : T.Modules} (q : M ⟶ N) (s : Γ(M, ⊤)) :
    ((Scheme.Modules.pullback f).map q).app ⊤
      (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app ⊤ s) =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app ⊤ (q.app ⊤ s) := by
  have h := (Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality q
  exact (ConcreteCategory.congr_hom
    (congrArg (fun k => Scheme.Modules.Hom.app k (⊤ : T.Opens)) h) s).symm

/-- Canonical pullback coefficient multiplication has the expected top value. -/
theorem pullbackTildeScalarMul_top_one {R : CommRingCat.{0}} {S : Scheme.{0}}
    (f : S ⟶ Spec R) (r : R) :
    (pullbackTildeScalarMul f r).val.app (op ⊤) (1 : Γ(S, ⊤)) =
      f.app ⊤ ((Scheme.ΓSpecIso R).inv r) := by
  let q : SheafOfModules.unit (Spec R).ringCatSheaf ⟶
      SheafOfModules.unit (Spec R).ringCatSheaf := tilde.map (scalarModuleMul r)
  change (pullbackUnitIso f).hom.app ⊤
    (((Scheme.Modules.pullback f).map q).app ⊤
      ((pullbackUnitIso f).inv.app ⊤ (1 : Γ(S, ⊤)))) = _
  rw [pullbackUnitIso_inv_top_one, pullbackMap_unit_top f q (1 : Γ(Spec R, ⊤))]
  have hq : Scheme.Modules.Hom.app q ⊤ (1 : Γ(Spec R, ⊤)) = (Scheme.ΓSpecIso R).inv r :=
    tildeScalarMul_top_one r
  rw [hq]
  exact pullbackUnitIso_unit_top f _

/-- The canonical tilde/pullback scalar is actual multiplication by its global section. -/
theorem pullbackTildeScalarMul_eq {R : CommRingCat.{0}} {S : Scheme.{0}}
    (f : S ⟶ Spec R) (r : R) :
    pullbackTildeScalarMul f r =
      unitGlobalSectionMul S (f.app ⊤ ((Scheme.ΓSpecIso R).inv r)) := by
  apply unitHom_eq_of_top_one
  rw [pullbackTildeScalarMul_top_one, unitGlobalSectionMul_one]
  simp

/-- The canonical tilde-unit comparison remains the identity after pullback. -/
theorem pullbackTildeSelf_hom {R : CommRingCat.{0}} {S : Scheme.{0}}
    (f : S ⟶ Spec R) :
    (Scheme.Modules.pullback f).map (tildeSelf (R := R)).hom =
      𝟙 ((Scheme.Modules.pullback f).obj (SheafOfModules.unit (Spec R).ringCatSheaf)) := by
  change (Scheme.Modules.pullback f).map
    (𝟙 (SheafOfModules.unit (Spec R).ringCatSheaf)) = _
  exact (Scheme.Modules.pullback f).map_id _

/-- The tilde-unit identity disappears before the canonical source unit map. -/
theorem pullbackTildeSelf_hom_comp {R : CommRingCat.{0}} {S : Scheme.{0}}
    (f : S ⟶ Spec R) :
    (Scheme.Modules.pullback f).map (tildeSelf (R := R)).hom ≫
        (pullbackUnitIso f).hom = (pullbackUnitIso f).hom := by
  rw [pullbackTildeSelf_hom]
  exact Category.id_comp _

end Scalar

section ModuleFrames
variable {B : Type} [CommRing B] {n : ℕ}

/-- The unchanged actual Ext/conormal comparison followed by its ordered frame. -/
def equationExtModuleFrameAtIdeal (f : Fin n → B)
    (hf : RegularEquationFamily n f) (I : Ideal B) (hfI : familyIdeal f = I) :
    idealTopExtModule I n ≅ ModuleCat.of (B ⧸ I) (B ⧸ I) :=
  equationExtConormalModuleIsoAtIdeal f hf I hfI ≪≫
    (dualDeterminantFrame (regularConormalBasisOfIdeal f hf I hfI)).toModuleIso

/-- The existing reversal sign is retained in the actual module frame. -/
theorem equationExtModuleFrameAtIdeal_apply (f : Fin n → B)
    (hf : RegularEquationFamily n f) (I : Ideal B) (hfI : familyIdeal f = I)
    (e : idealTopExtModule I n) :
    (equationExtModuleFrameAtIdeal f hf I hfI).hom e =
      (-1 : B ⧸ I) ^ (n * (n - 1) / 2) * equationExtQuotientAtIdeal f hf I hfI e :=
  equationExtConormalAtIdeal_coordinate f hf I hfI e

/-- The full actual module-frame transition, proved from the Yoneda determinant law.
Both frames retain the same exterior-adapter sign. -/
theorem equationExtModuleFrameAtIdeal_transition (f g : Fin n → B)
    (hf : RegularEquationFamily n f) (hg : RegularEquationFamily n g)
    (I : Ideal B) (hfI : familyIdeal f = I) (hgI : familyIdeal g = I)
    (a : Matrix (Fin n) (Fin n) B) (ha : ∀ b, g b = ∑ d, a b d * f d) :
    (equationExtModuleFrameAtIdeal g hg I hgI).hom =
      (equationExtModuleFrameAtIdeal f hf I hfI).hom ≫
        scalarModuleMul (R := CommRingCat.of (B ⧸ I))
          (equationExtQuotientAtIdeal g hg I hgI
            (equationExtGeneratorAtIdeal f hf I hfI)) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro e
  change (equationExtModuleFrameAtIdeal g hg I hgI).hom e =
    equationExtQuotientAtIdeal g hg I hgI (equationExtGeneratorAtIdeal f hf I hfI) *
      (equationExtModuleFrameAtIdeal f hf I hfI).hom e
  rw [equationExtModuleFrameAtIdeal_apply, equationExtModuleFrameAtIdeal_apply,
    equationExtQuotientAtIdeal_matrix f g hf hg I hfI hgI a ha,
    equationExtQuotientAtIdeal_matrix f g hf hg I hfI hgI a ha,
    equationExtQuotientAtIdeal_generator, mul_one]
  exact mul_left_comm _ _ _

end ModuleFrames

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c)

/-- The coordinate of the actual k-equation Yoneda generator in the actual
j-equation Ext coordinate on one common affine refinement. -/
def atlasExtTransitionValue (j k : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k) : Γ(X, i ⁻¹ᵁ V) :=
  affineQuotientEquiv (i.app V) (i.app_surjective V hV)
    (equationExtQuotientAtIdeal (atlasEquationFamilyOn A j hj)
      (atlasEquationFamilyOn_regular A j hV hj) (RingHom.ker (i.app V).hom)
      (atlasEquationFamilyOn_ideal A j hV hj)
      (equationExtGeneratorAtIdeal (atlasEquationFamilyOn A k hk)
        (atlasEquationFamilyOn_regular A k hV hk) (RingHom.ker (i.app V).hom)
        (atlasEquationFamilyOn_ideal A k hV hk)))

/-- Canonical affine-open charts preserve the specified ring coefficient. -/
theorem affineOpenSpecMap_scalar_top {S : Scheme.{0}} {U : S.Opens}
    (hU : IsAffineOpen U) {R : CommRingCat.{0}} (β : R ⟶ Γ(S, U)) (r : R) :
    (hU.isoSpec.hom ≫ Spec.map β).appTop ((Scheme.ΓSpecIso R).inv r) =
      U.topIso.inv (β r) := by
  have h : (Scheme.ΓSpecIso R).inv ≫ (hU.isoSpec.hom ≫ Spec.map β).appTop =
      β ≫ U.topIso.inv := by
    rw [Scheme.Hom.comp_appTop, IsAffineOpen.isoSpec_hom_appTop]
    rw [← Category.assoc, ← Scheme.ΓSpecIso_inv_naturality β]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact ConcreteCategory.congr_hom h r

/-- The existing source chart sends a quotient coefficient to its actual section. -/
theorem affineSourceChartMap_scalar_top {V : Y.Opens} (hV : IsAffineOpen V)
    (r : Γ(Y, V) ⧸ RingHom.ker (i.app V).hom) :
    (affineSourceChartMap i V hV).app ⊤
      ((Scheme.ΓSpecIso (CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))).inv r) =
    (i ⁻¹ᵁ V).topIso.inv
      (affineQuotientEquiv (i.app V) (i.app_surjective V hV) r) := by
  exact affineOpenSpecMap_scalar_top (hV.preimage i)
    (CommRingCat.ofHom (affineQuotientEquiv (i.app V) (i.app_surjective V hV)).toRingHom) r

/-- The refined frame is the canonical tilde/pullback of its original actual module frame. -/
theorem atlasRefinedExtSheafFrame_hom_eq_module (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (hj : V ≤ A.U j) :
    (atlasRefinedExtSheafFrame A j hV hj).hom =
      (Scheme.Modules.pullback (affineSourceChartMap i V hV)).map
        ((tilde.functor (CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))).map
          (equationExtModuleFrameAtIdeal (atlasEquationFamilyOn A j hj)
          (atlasEquationFamilyOn_regular A j hV hj) (RingHom.ker (i.app V).hom)
          (atlasEquationFamilyOn_ideal A j hV hj)).hom) ≫
        (pullbackUnitIso (affineSourceChartMap i V hV)).hom := by
  simp only [atlasRefinedExtSheafFrame, atlasRefinedExtConormalIso,
    atlasRefinedDualConormalSheafFrame, atlasExtConormalOn,
    equationExtConormalTildeIsoAtIdeal, equationDualConormalTildeFrameAtIdeal,
    equationExtModuleFrameAtIdeal, Iso.trans_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc, pullbackTildeSelf_hom_comp]

/-- Full sheaf-morphism transition on the same actual refined Ext sheaf.
Its scalar is genuine multiplication by the actual Yoneda transition section. -/
theorem atlasRefinedExtSheafFrame_transition (j k : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k) :
    (atlasRefinedExtSheafFrame A j hV hj).hom =
      (atlasRefinedExtSheafFrame A k hV hk).hom ≫
        unitGlobalSectionMul (i ⁻¹ᵁ V).toScheme
          ((i ⁻¹ᵁ V).topIso.inv (atlasExtTransitionValue A j k hV hj hk)) := by
  let r := equationExtQuotientAtIdeal (atlasEquationFamilyOn A j hj)
    (atlasEquationFamilyOn_regular A j hV hj) (RingHom.ker (i.app V).hom)
    (atlasEquationFamilyOn_ideal A j hV hj)
    (equationExtGeneratorAtIdeal (atlasEquationFamilyOn A k hk)
      (atlasEquationFamilyOn_regular A k hV hk) (RingHom.ker (i.app V).hom)
      (atlasEquationFamilyOn_ideal A k hV hk))
  have hm := equationExtModuleFrameAtIdeal_transition
    (atlasEquationFamilyOn A k hk) (atlasEquationFamilyOn A j hj)
    (atlasEquationFamilyOn_regular A k hV hk) (atlasEquationFamilyOn_regular A j hV hj)
    (RingHom.ker (i.app V).hom) (atlasEquationFamilyOn_ideal A k hV hk)
    (atlasEquationFamilyOn_ideal A j hV hj) (atlasEquationMatrix A j k hV hj hk)
    (atlasEquationMatrix_spec A j k hV hj hk)
  have hs : pullbackTildeScalarMul (affineSourceChartMap i V hV) r =
      unitGlobalSectionMul (i ⁻¹ᵁ V).toScheme
        ((i ⁻¹ᵁ V).topIso.inv (atlasExtTransitionValue A j k hV hj hk)) := by
    rw [pullbackTildeScalarMul_eq, affineSourceChartMap_scalar_top]
    rfl
  rw [← hs, atlasRefinedExtSheafFrame_hom_eq_module,
    atlasRefinedExtSheafFrame_hom_eq_module, hm]
  change _ = _ ≫ ((pullbackUnitIso (affineSourceChartMap i V hV)).inv ≫
    (Scheme.Modules.pullback (affineSourceChartMap i V hV)).map
      ((tilde.functor (CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))).map
        (scalarModuleMul r)) ≫ (pullbackUnitIso (affineSourceChartMap i V hV)).hom)
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  rfl


end ArithCoh.SerreLambda
