import RequestProject.Archimedean.RefinedOriginalConormalFrames
import RequestProject.RelativeCanonical.OriginalFreeFramePullbackUnit
import RequestProject.Archimedean.OriginalPullbackUnitNaturality
import RequestProject.Archimedean.ComplexFibreExtendedConormal

/-!
# Actual original frames under one further open refinement

All comparison maps below are the canonical scheme restriction and pullback
comparisons. The frames remain the original equation frame and original
inverse-determinant frame. No frame-compatibility identity is an input.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

section Coherence

variable {W X Y Z : Scheme.{0}}

/-- The canonical unit comparison is compatible with composite pullback. -/
theorem originalPullbackUnitIso_comp (p : X ⟶ Y) (q : Y ⟶ Z) :
    (Scheme.Modules.pullbackComp p q).hom.app (SheafOfModules.unit Z.ringCatSheaf) ≫
      (pullbackUnitIso (p ≫ q)).hom =
    (Scheme.Modules.pullback p).map (pullbackUnitIso q).hom ≫
      (pullbackUnitIso p).hom := by
  let U := SheafOfModules.unit Z.ringCatSheaf
  let v := (Scheme.Modules.pullback p).map (pullbackUnitIso q).hom ≫
    (pullbackUnitIso p).hom
  have hn := ((Scheme.Modules.pushforwardComp p q).hom.naturality v).symm
  have hp := pullbackProjection_unit p (pullbackUnitIso q).hom
  have hq := pullbackProjection_unit q (𝟙 U)
  have hpq := pullbackProjection_unit (p ≫ q) (𝟙 U)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at hq hpq
  apply ((Scheme.Modules.pullbackComp p q).app U).eq_inv_comp.mp
  apply ((Scheme.Modules.pullbackPushforwardAdjunction (p ≫ q)).homEquiv _ _).injective
  change (Scheme.Modules.pullbackPushforwardAdjunction (p ≫ q)).unit.app U ≫
      (Scheme.Modules.pushforward (p ≫ q)).map (pullbackUnitIso (p ≫ q)).hom =
    (Scheme.Modules.pullbackPushforwardAdjunction (p ≫ q)).unit.app U ≫
      (Scheme.Modules.pushforward (p ≫ q)).map
        ((Scheme.Modules.pullbackComp p q).inv.app U ≫ v)
  rw [hpq]
  symm
  calc
    _ = (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app U ≫
        (Scheme.Modules.pushforward q).map
          ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
            ((Scheme.Modules.pullback q).obj U)) ≫
        (Scheme.Modules.pushforwardComp p q).hom.app
          ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback q).obj U)) ≫
        (Scheme.Modules.pushforward (p ≫ q)).map v := by
      simpa only [CategoryTheory.Functor.map_comp, Category.assoc] using
        congrArg (fun z => z ≫ (Scheme.Modules.pushforward (p ≫ q)).map v)
          (originalPullbackComp_unit p q U)
    _ = (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app U ≫
        (Scheme.Modules.pushforward q).map
          ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
            ((Scheme.Modules.pullback q).obj U) ≫
            (Scheme.Modules.pushforward p).map v) ≫
        (Scheme.Modules.pushforwardComp p q).hom.app
          (SheafOfModules.unit X.ringCatSheaf) := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      rw [hn] <;> simp only [CategoryTheory.Functor.comp_map]
    _ = (Scheme.Modules.pullbackPushforwardAdjunction q).unit.app U ≫
        (Scheme.Modules.pushforward q).map
          ((pullbackUnitIso q).hom ≫
            SheafOfModules.unitToPushforwardObjUnit p.toRingCatSheafHom) ≫
        (Scheme.Modules.pushforwardComp p q).hom.app
          (SheafOfModules.unit X.ringCatSheaf) := by rw [hp]
    _ = SheafOfModules.unitToPushforwardObjUnit q.toRingCatSheafHom ≫
        (Scheme.Modules.pushforward q).map
          (SheafOfModules.unitToPushforwardObjUnit p.toRingCatSheafHom) ≫
        (Scheme.Modules.pushforwardComp p q).hom.app
          (SheafOfModules.unit X.ringCatSheaf) := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      rw [← Category.assoc, hq]
    _ = _ := by
      apply Scheme.Modules.hom_ext
      intro V
      rfl

/-- The explicit open-restriction composition has the composed unit. -/
theorem originalRestrictComp_unit (p : X ⟶ Y) (q : Y ⟶ Z)
    [IsOpenImmersion p] [IsOpenImmersion q] (M : Z.Modules) :
    (Scheme.Modules.restrictAdjunction (p ≫ q)).unit.app M ≫
      (Scheme.Modules.pushforward (p ≫ q)).map
        ((Scheme.Modules.restrictFunctorComp p q).hom.app M) =
    (Scheme.Modules.restrictAdjunction q).unit.app M ≫
      (Scheme.Modules.pushforward q).map
        ((Scheme.Modules.restrictAdjunction p).unit.app (M.restrict q)) ≫
      (Scheme.Modules.pushforwardComp p q).hom.app ((M.restrict q).restrict p) := by
  apply Scheme.Modules.hom_ext
  intro U
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.restrictAdjunction_unit_app_app,
    Scheme.Modules.restrictFunctorComp_hom_app_app,
    Scheme.Modules.pushforwardComp_hom_app_app, Scheme.Modules.restrict_map,
    Category.comp_id]
  apply ConcreteCategory.hom_ext
  intro x
  change (M.presheaf.map _ ≫ M.presheaf.map _) x =
    (M.presheaf.map _ ≫ M.presheaf.map _) x
  simp only [← CategoryTheory.Functor.map_comp]
  exact congrArg (fun u => M.presheaf.map u x) (Subsingleton.elim _ _)

/-- Restriction-to-pullback respects actual open composition. -/
theorem originalRestrictPullback_comp (p : X ⟶ Y) (q : Y ⟶ Z)
    [IsOpenImmersion p] [IsOpenImmersion q] (M : Z.Modules) :
    (Scheme.Modules.restrictFunctorIsoPullback (p ≫ q)).hom.app M =
    (Scheme.Modules.restrictFunctorComp p q).hom.app M ≫
      (Scheme.Modules.restrictFunctor p).map
        ((Scheme.Modules.restrictFunctorIsoPullback q).hom.app M) ≫
      (Scheme.Modules.restrictFunctorIsoPullback p).hom.app
        ((Scheme.Modules.pullback q).obj M) ≫
      (Scheme.Modules.pullbackComp p q).hom.app M := by
  let u := (Scheme.Modules.restrictFunctorIsoPullback q).hom.app M
  let v := (Scheme.Modules.restrictFunctor p).map u ≫
    (Scheme.Modules.restrictFunctorIsoPullback p).hom.app
      ((Scheme.Modules.pullback q).obj M)
  have hv : (Scheme.Modules.restrictAdjunction p).unit.app (M.restrict q) ≫
      (Scheme.Modules.pushforward p).map v =
    u ≫ (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
      ((Scheme.Modules.pullback q).obj M) := by
    have hu := (Scheme.Modules.restrictAdjunction p).unit.naturality u
    change u ≫ (Scheme.Modules.restrictAdjunction p).unit.app
        ((Scheme.Modules.pullback q).obj M) =
      (Scheme.Modules.restrictAdjunction p).unit.app (M.restrict q) ≫
        (Scheme.Modules.pushforward p).map ((Scheme.Modules.restrictFunctor p).map u) at hu
    dsimp only [v]
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← hu,
      Category.assoc, originalRestrictPullback_unit]
  have hn := ((Scheme.Modules.pushforwardComp p q).hom.naturality v).symm
  apply (cancel_mono ((Scheme.Modules.pullbackComp p q).inv.app M)).mp
  simp only [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  apply ((Scheme.Modules.restrictAdjunction (p ≫ q)).homEquiv _ _).injective
  change (Scheme.Modules.restrictAdjunction (p ≫ q)).unit.app M ≫
      (Scheme.Modules.pushforward (p ≫ q)).map
        ((Scheme.Modules.restrictFunctorIsoPullback (p ≫ q)).hom.app M ≫
          (Scheme.Modules.pullbackComp p q).inv.app M) =
    (Scheme.Modules.restrictAdjunction (p ≫ q)).unit.app M ≫
      (Scheme.Modules.pushforward (p ≫ q)).map
        ((Scheme.Modules.restrictFunctorComp p q).hom.app M ≫ v)
  rw [CategoryTheory.Functor.map_comp, ← Category.assoc,
    originalRestrictPullback_unit (p ≫ q) M]
  rw [originalPullbackComp_unit p q M]
  symm
  calc
    _ = (Scheme.Modules.restrictAdjunction q).unit.app M ≫
        (Scheme.Modules.pushforward q).map
          ((Scheme.Modules.restrictAdjunction p).unit.app (M.restrict q)) ≫
        (Scheme.Modules.pushforwardComp p q).hom.app ((M.restrict q).restrict p) ≫
        (Scheme.Modules.pushforward (p ≫ q)).map v := by
      simpa only [CategoryTheory.Functor.map_comp, Category.assoc] using
        congrArg (fun z => z ≫ (Scheme.Modules.pushforward (p ≫ q)).map v)
          (originalRestrictComp_unit p q M)
    _ = (Scheme.Modules.restrictAdjunction q).unit.app M ≫
        (Scheme.Modules.pushforward q).map
          ((Scheme.Modules.restrictAdjunction p).unit.app (M.restrict q) ≫
            (Scheme.Modules.pushforward p).map v) ≫
        (Scheme.Modules.pushforwardComp p q).hom.app
          ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback q).obj M)) := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      rw [hn] <;> simp only [CategoryTheory.Functor.comp_map]
    _ = (Scheme.Modules.restrictAdjunction q).unit.app M ≫
        (Scheme.Modules.pushforward q).map
          (u ≫ (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app
            ((Scheme.Modules.pullback q).obj M)) ≫
        (Scheme.Modules.pushforwardComp p q).hom.app
          ((Scheme.Modules.pullback p).obj ((Scheme.Modules.pullback q).obj M)) := by rw [hv]
    _ = _ := by
      simp only [CategoryTheory.Functor.map_comp, Category.assoc]
      rw [← Category.assoc, originalRestrictPullback_unit q M]

/-- Component form of the actual pullback associator. -/
theorem originalPullbackComp_assoc (p : W ⟶ X) (q : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) :
    (Scheme.Modules.pullbackComp p q).hom.app ((Scheme.Modules.pullback g).obj M) ≫
      (Scheme.Modules.pullbackComp (p ≫ q) g).hom.app M =
    (Scheme.Modules.pullback p).map ((Scheme.Modules.pullbackComp q g).hom.app M) ≫
      (Scheme.Modules.pullbackComp p (q ≫ g)).hom.app M := by
  have h := congrArg (fun e => e.hom.app M)
    (SheafOfModules.pullback_assoc g.toRingCatSheafHom q.toRingCatSheafHom
      p.toRingCatSheafHom)
  simpa only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.comp_obj,
    Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.associator_inv_app, Category.id_comp] using h

/-- The same associator with the final original-chart comparison inverted. -/
theorem originalPullbackComp_assoc_inv (p : W ⟶ X) (q : X ⟶ Y) (g : Y ⟶ Z)
    (M : Z.Modules) :
    (Scheme.Modules.pullbackComp p (q ≫ g)).hom.app M ≫
      (Scheme.Modules.pullbackComp (p ≫ q) g).inv.app M =
    (Scheme.Modules.pullback p).map ((Scheme.Modules.pullbackComp q g).inv.app M) ≫
      (Scheme.Modules.pullbackComp p q).hom.app ((Scheme.Modules.pullback g).obj M) := by
  apply (cancel_epi
    ((Scheme.Modules.pullback p).map ((Scheme.Modules.pullbackComp q g).hom.app M))).mp
  simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp,
    Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← originalPullbackComp_assoc]
  simp only [Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _

/-- Equality of geometric maps is respected by the actual composition comparison. -/
theorem originalPullbackComp_congr (p : X ⟶ Y) {q q' : Y ⟶ Z}
    (h : q = q') (M : Z.Modules) :
    (Scheme.Modules.pullbackComp p q).hom.app M ≫
      (Scheme.Modules.pullbackCongr (congrArg (fun t => p ≫ t) h)).hom.app M =
    (Scheme.Modules.pullback p).map ((Scheme.Modules.pullbackCongr h).hom.app M) ≫
      (Scheme.Modules.pullbackComp p q').hom.app M := by
  subst q'
  simp [Scheme.Modules.pullbackCongr]

/-- The finite-free target is detected by its actual coordinate projections. -/
theorem originalFree_hom_ext {M : X.Modules} {n : ℕ}
    {s t : M ⟶ SheafOfModules.free (R := X.ringCatSheaf) (Fin n)}
    (h : ∀ r, s ≫ freeSheafProjection X.ringCatSheaf n r =
      t ≫ freeSheafProjection X.ringCatSheaf n r) : s = t := by
  letI : HasFiniteBiproducts (SheafOfModules.{0} X.ringCatSheaf) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  apply (cancel_mono (biproductIso (C := SheafOfModules.{0} X.ringCatSheaf)
    (fun _ : Fin n => SheafOfModules.unit X.ringCatSheaf)).inv).mp
  apply Pi.hom_ext
  intro r
  simpa only [Category.assoc, freeSheafProjection] using h r

/-- Finite-free pullback comparison has the same composition normalization. -/
theorem originalPullbackFreeIso_comp (p : X ⟶ Y) (q : Y ⟶ Z) (n : ℕ) :
    (Scheme.Modules.pullbackComp p q).hom.app
        (SheafOfModules.free (R := Z.ringCatSheaf) (Fin n)) ≫
      (SheafOfModules.pullbackObjFreeIso (p ≫ q).toRingCatSheafHom (Fin n)).hom =
    (Scheme.Modules.pullback p).map
        (SheafOfModules.pullbackObjFreeIso q.toRingCatSheafHom (Fin n)).hom ≫
      (SheafOfModules.pullbackObjFreeIso p.toRingCatSheafHom (Fin n)).hom := by
  apply originalFree_hom_ext
  intro r
  simp only [Category.assoc]
  rw [pullbackObjFreeIso_projection (p ≫ q) n r,
    pullbackObjFreeIso_projection p n r]
  rw [← Category.assoc, ← (Scheme.Modules.pullbackComp p q).hom.naturality]
  rw [Category.assoc, originalPullbackUnitIso_comp]
  simp only [CategoryTheory.Functor.comp_map, Category.assoc]
  rw [← (Scheme.Modules.pullback p).map_comp_assoc
    (SheafOfModules.pullbackObjFreeIso q.toRingCatSheafHom (Fin n)).hom
    (freeSheafProjection Y.ringCatSheaf n r) (pullbackUnitIso p).hom,
    pullbackObjFreeIso_projection q n r]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]

/-- A geometric factorization square remains the same square after one pullback. -/
@[reassoc]
theorem originalPullbackFactorization_comp {V : Scheme.{0}}
    (p : W ⟶ X) (j : X ⟶ Y) (g : Y ⟶ Z)
    (a : X ⟶ V) (i : V ⟶ Z) (h : j ≫ g = a ≫ i)
    (hB : (p ≫ j) ≫ g = (p ≫ a) ≫ i) (M : Z.Modules) :
    (Scheme.Modules.pullbackComp p j).hom.app ((Scheme.Modules.pullback g).obj M) ≫
      (Scheme.Modules.pullbackComp (p ≫ j) g).hom.app M ≫
      (Scheme.Modules.pullbackCongr hB).hom.app M ≫
      (Scheme.Modules.pullbackComp (p ≫ a) i).inv.app M =
    (Scheme.Modules.pullback p).map
      ((Scheme.Modules.pullbackComp j g).hom.app M ≫
        (Scheme.Modules.pullbackCongr h).hom.app M ≫
        (Scheme.Modules.pullbackComp a i).inv.app M) ≫
      (Scheme.Modules.pullbackComp p a).hom.app ((Scheme.Modules.pullback i).obj M) := by
  have hc := originalPullbackComp_congr p h M
  change (Scheme.Modules.pullbackComp p (j ≫ g)).hom.app M ≫
      (Scheme.Modules.pullbackCongr hB).hom.app M = _ at hc
  have hc' := congrArg (fun z => z ≫
    (Scheme.Modules.pullbackComp (p ≫ a) i).inv.app M) hc
  simp only [Category.assoc] at hc'
  rw [← Category.assoc, ← Category.assoc, originalPullbackComp_assoc]
  simp only [Category.assoc]
  rw [hc', originalPullbackComp_assoc_inv]
  simp only [CategoryTheory.Functor.map_comp, Category.assoc]

end Coherence

section OriginalFrames

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable {T B : CommRingCat.{0}}
variable (p : Spec B ⟶ Spec T) [IsOpenImmersion p]
variable (j : Spec T ⟶ complexFibre C.toProjectiveFlatRelativeCurve σ)
variable [IsOpenImmersion j]
variable (k : C.regularImmersion.ι)
variable (a : Spec T ⟶ (conormalCover C k).toScheme)
variable (h : j ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ =
  a ≫ (conormalCover C k).ι)

include h in
/-- The original-chart factorization on the smaller actual open is derived. -/
theorem refinedOriginalFactorization_comp :
    (p ≫ j) ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ =
      (p ≫ a) ≫ (conormalCover C k).ι := by
  simpa only [Category.assoc] using congrArg (fun t => p ≫ t) h

/-- The actual original restriction comparison commutes with one more open restriction. -/
theorem refinedOriginalRestrictionIso_comp (M : C.X.Modules) :
    (refinedOriginalRestrictionIso C σ B (p ≫ j) k (p ≫ a)
      (refinedOriginalFactorization_comp C σ p j k a h) M).hom =
    (Scheme.Modules.restrictFunctorComp p j).hom.app
      (complexLine C.toProjectiveFlatRelativeCurve σ M) ≫
    (Scheme.Modules.restrictFunctor p).map
      (refinedOriginalRestrictionIso C σ T j k a h M).hom ≫
    (Scheme.Modules.restrictFunctorIsoPullback p).hom.app
      ((Scheme.Modules.pullback a).obj (M.restrict (conormalCover C k).ι)) ≫
    (Scheme.Modules.pullbackComp p a).hom.app (M.restrict (conormalCover C k).ι) := by
  rw [(Scheme.Modules.restrictFunctorIsoPullback p).hom.naturality_assoc]
  simp only [refinedOriginalRestrictionIso, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
    CategoryTheory.Functor.mapIso_hom, CategoryTheory.Functor.map_comp]
  rw [originalRestrictPullback_comp]
  simp only [Category.assoc]
  rw [(Scheme.Modules.restrictFunctorIsoPullback p).hom.naturality_assoc]
  dsimp only [complexLine]
  rw [originalPullbackFactorization_comp_assoc p j
    (complexFibreι C.toProjectiveFlatRelativeCurve σ) a (conormalCover C k).ι h
    (refinedOriginalFactorization_comp C σ p j k a h) M]
  rw [← (Scheme.Modules.pullbackComp p a).hom.naturality]
  simp only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.comp_map, Category.assoc]

/-- The original inverse-determinant frame commutes with actual open refinement. -/
theorem refinedNormalFrame_comp :
    (refinedNormalFrame C σ B (p ≫ j) k (p ≫ a)
      (refinedOriginalFactorization_comp C σ p j k a h)).hom =
    (Scheme.Modules.restrictFunctorComp p j).hom.app
      (complexLine C.toProjectiveFlatRelativeCurve σ (arithmeticNormalDeterminant C)) ≫
    (Scheme.Modules.restrictFunctor p).map (refinedNormalFrame C σ T j k a h).hom ≫
    (Scheme.Modules.restrictFunctorIsoPullback p).hom.app
      (SheafOfModules.unit (Spec T).ringCatSheaf) ≫
    (pullbackUnitIso p).hom := by
  rw [(Scheme.Modules.restrictFunctorIsoPullback p).hom.naturality_assoc]
  simp only [refinedNormalFrame, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.map_comp, Category.assoc]
  rw [refinedOriginalRestrictionIso_comp]
  simp only [Category.assoc]
  rw [← (Scheme.Modules.pullbackComp p a).hom.naturality_assoc,
    originalPullbackUnitIso_comp]
  simp only [CategoryTheory.Functor.comp_map, Category.assoc]
  rw [(Scheme.Modules.restrictFunctorIsoPullback p).hom.naturality_assoc]

/-- The actual equation-normalized conormal frame has the same restriction square. -/
theorem refinedConormalFrame_comp :
    (refinedConormalFrame C σ B (p ≫ j) k (p ≫ a)
      (refinedOriginalFactorization_comp C σ p j k a h)).hom =
    (Scheme.Modules.restrictFunctorComp p j).hom.app
      (complexLine C.toProjectiveFlatRelativeCurve σ (immersionConormalSheaf C.embedding)) ≫
    (Scheme.Modules.restrictFunctor p).map (refinedConormalFrame C σ T j k a h).hom ≫
    (Scheme.Modules.restrictFunctorIsoPullback p).hom.app
      (SheafOfModules.free (R := (Spec T).ringCatSheaf) (Fin C.codimension)) ≫
    (SheafOfModules.pullbackObjFreeIso p.toRingCatSheafHom (Fin C.codimension)).hom := by
  rw [(Scheme.Modules.restrictFunctorIsoPullback p).hom.naturality_assoc]
  simp only [refinedConormalFrame, Iso.trans_hom, CategoryTheory.Functor.mapIso_hom,
    CategoryTheory.Functor.map_comp, Category.assoc]
  rw [refinedOriginalRestrictionIso_comp]
  simp only [Category.assoc]
  rw [← (Scheme.Modules.pullbackComp p a).hom.naturality_assoc,
    originalPullbackFreeIso_comp]
  simp only [CategoryTheory.Functor.comp_map, Category.assoc]
  rw [(Scheme.Modules.restrictFunctorIsoPullback p).hom.naturality_assoc]

/-- The literal restriction comparison for an identified smaller open. -/
def originalFrameRestrictionIso
    (jB : Spec B ⟶ complexFibre C.toProjectiveFlatRelativeCurve σ)
    [IsOpenImmersion jB] (hj : jB = p ≫ j)
    (G : (complexFibre C.toProjectiveFlatRelativeCurve σ).Modules) :
    G.restrict jB ≅ (G.restrict j).restrict p :=
  (Scheme.Modules.restrictFunctorCongr hj).app G ≪≫
    (Scheme.Modules.restrictFunctorComp p j).app G

include h in
/-- The new original-chart factorization follows from the actual open comparison. -/
theorem refinedOriginalFactorization_refinement
    (jB : Spec B ⟶ complexFibre C.toProjectiveFlatRelativeCurve σ)
    (hj : jB = p ≫ j) :
    jB ≫ complexFibreι C.toProjectiveFlatRelativeCurve σ =
      (p ≫ a) ≫ (conormalCover C k).ι := by
  rw [hj]
  exact refinedOriginalFactorization_comp C σ p j k a h

/-- The normal frame square with its literal congruence-plus-restriction map. -/
theorem refinedNormalFrame_refinement
    (jB : Spec B ⟶ complexFibre C.toProjectiveFlatRelativeCurve σ)
    [IsOpenImmersion jB] (hj : jB = p ≫ j) :
    (refinedNormalFrame C σ B jB k (p ≫ a)
      (refinedOriginalFactorization_refinement C σ p j k a h jB hj)).hom =
    (originalFrameRestrictionIso C σ p j jB hj
      (complexLine C.toProjectiveFlatRelativeCurve σ (arithmeticNormalDeterminant C))).hom ≫
    (Scheme.Modules.restrictFunctor p).map (refinedNormalFrame C σ T j k a h).hom ≫
    (Scheme.Modules.restrictFunctorIsoPullback p).hom.app
      (SheafOfModules.unit (Spec T).ringCatSheaf) ≫
    (pullbackUnitIso p).hom := by
  subst jB
  have he (G : (complexFibre C.toProjectiveFlatRelativeCurve σ).Modules) :
      (Scheme.Modules.restrictFunctorCongr (rfl : p ≫ j = p ≫ j)).hom.app G = 𝟙 _ := by
    apply Scheme.Modules.hom_ext
    intro U
    simp only [Scheme.Modules.restrictFunctorCongr_hom_app_app, eqToHom_refl, op_id,
      CategoryTheory.Functor.map_id, Scheme.Modules.Hom.id_app]
    rfl
  simpa only [originalFrameRestrictionIso, Iso.trans_hom, Iso.app_hom, he,
    Category.id_comp] using refinedNormalFrame_comp C σ p j k a h

/-- The equation frame square with its literal congruence-plus-restriction map. -/
theorem refinedConormalFrame_refinement
    (jB : Spec B ⟶ complexFibre C.toProjectiveFlatRelativeCurve σ)
    [IsOpenImmersion jB] (hj : jB = p ≫ j) :
    (refinedConormalFrame C σ B jB k (p ≫ a)
      (refinedOriginalFactorization_refinement C σ p j k a h jB hj)).hom =
    (originalFrameRestrictionIso C σ p j jB hj
      (complexLine C.toProjectiveFlatRelativeCurve σ (immersionConormalSheaf C.embedding))).hom ≫
    (Scheme.Modules.restrictFunctor p).map (refinedConormalFrame C σ T j k a h).hom ≫
    (Scheme.Modules.restrictFunctorIsoPullback p).hom.app
      (SheafOfModules.free (R := (Spec T).ringCatSheaf) (Fin C.codimension)) ≫
    (SheafOfModules.pullbackObjFreeIso p.toRingCatSheafHom (Fin C.codimension)).hom := by
  subst jB
  have he (G : (complexFibre C.toProjectiveFlatRelativeCurve σ).Modules) :
      (Scheme.Modules.restrictFunctorCongr (rfl : p ≫ j = p ≫ j)).hom.app G = 𝟙 _ := by
    apply Scheme.Modules.hom_ext
    intro U
    simp only [Scheme.Modules.restrictFunctorCongr_hom_app_app, eqToHom_refl, op_id,
      CategoryTheory.Functor.map_id, Scheme.Modules.Hom.id_app]
    rfl
  simpa only [originalFrameRestrictionIso, Iso.trans_hom, Iso.app_hom, he,
    Category.id_comp] using refinedConormalFrame_comp C σ p j k a h

end OriginalFrames

namespace OriginalConormalFrameRefinement

open ComplexFibreExtendedConormal

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {T B : CommRingCat.{0}}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ T) (β : T ⟶ B)
variable [IsOpenImmersion (Spec.map f)] [IsOpenImmersion (Spec.map β)]

/-- The smaller refined chart is literally the composite spectrum refinement. -/
theorem chartMap_comp :
    refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ β) =
      Spec.map β ≫ refinedChartMap C.toProjectiveFlatRelativeCurve σ i f := by
  simp only [refinedChartMap, Spec.map_comp, Category.assoc]

instance composite_isOpenImmersion : IsOpenImmersion (Spec.map (f ≫ β)) := by
  rw [Spec.map_comp]
  infer_instance

/-- The actual restriction map used by both frame squares. -/
def restrictionIso (G : (complexFibre C.toProjectiveFlatRelativeCurve σ).Modules) :
    G.restrict (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ β)) ≅
      (G.restrict (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f)).restrict
        (Spec.map β) :=
  originalFrameRestrictionIso C σ (Spec.map β)
    (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f)
    (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ β))
    (chartMap_comp C σ i f β) G

variable (k : C.regularImmersion.ι)
variable (a : Spec T ⟶ (conormalCover C k).toScheme)
variable (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i f ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ = a ≫ (conormalCover C k).ι)

include h in
/-- Original-chart factorization after the literal ring refinement. -/
theorem factorization :
    refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ β) ≫
        complexFibreι C.toProjectiveFlatRelativeCurve σ =
      (Spec.map β ≫ a) ≫ (conormalCover C k).ι :=
  refinedOriginalFactorization_refinement C σ (Spec.map β)
    (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) k a h
    (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ β))
    (chartMap_comp C σ i f β)

/-- The required actual inverse-determinant frame square at fixed original chart. -/
theorem normalFrame_square :
    (refinedNormalFrame C σ B
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ β)) k
      (Spec.map β ≫ a) (factorization C σ i f β k a h)).hom =
    (restrictionIso C σ i f β
      (complexLine C.toProjectiveFlatRelativeCurve σ (arithmeticNormalDeterminant C))).hom ≫
    (Scheme.Modules.restrictFunctor (Spec.map β)).map
      (refinedNormalFrame C σ T
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) k a h).hom ≫
    (Scheme.Modules.restrictFunctorIsoPullback (Spec.map β)).hom.app
      (SheafOfModules.unit (Spec T).ringCatSheaf) ≫
    (pullbackUnitIso (Spec.map β)).hom :=
  refinedNormalFrame_refinement C σ (Spec.map β)
    (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) k a h
    (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ β))
    (chartMap_comp C σ i f β)

/-- The required actual equation-normalized conormal frame square. -/
theorem conormalFrame_square :
    (refinedConormalFrame C σ B
      (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ β)) k
      (Spec.map β ≫ a) (factorization C σ i f β k a h)).hom =
    (restrictionIso C σ i f β
      (complexLine C.toProjectiveFlatRelativeCurve σ (immersionConormalSheaf C.embedding))).hom ≫
    (Scheme.Modules.restrictFunctor (Spec.map β)).map
      (refinedConormalFrame C σ T
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) k a h).hom ≫
    (Scheme.Modules.restrictFunctorIsoPullback (Spec.map β)).hom.app
      (SheafOfModules.free (R := (Spec T).ringCatSheaf) (Fin C.codimension)) ≫
    (SheafOfModules.pullbackObjFreeIso (Spec.map β).toRingCatSheafHom
      (Fin C.codimension)).hom :=
  refinedConormalFrame_refinement C σ (Spec.map β)
    (refinedChartMap C.toProjectiveFlatRelativeCurve σ i f) k a h
    (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ β))
    (chartMap_comp C σ i f β)

end OriginalConormalFrameRefinement

end ArithCoh.Archimedean
