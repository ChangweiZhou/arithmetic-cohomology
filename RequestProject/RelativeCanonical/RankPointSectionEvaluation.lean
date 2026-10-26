import RequestProject.RelativeCanonical.RankPointFreeCoordinatesNormalization
import RequestProject.RelativeCanonical.RankPointFreeProjectionTransport
import RequestProject.RelativeCanonical.RankPointProjectionPullbackUnit
import RequestProject.RelativeCanonical.GeometricComplexPointSection
import RequestProject.RelativeCanonical.GeometricComplexUnitCoordinates

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# Original point-section evaluation in the actual finite-rank coordinates

UNCOMPILED SOURCE-ONLY CANDIDATE. No kernel acceptance claim.

The original rank-frame coordinate on every genuine subopen is evaluated by
the original scheme point. The proof follows the actual pullback adjunction
unit, the actual free-sheaf projections, and the original scalar appLE map.
There is no added point-coordinate compatibility premise, basis choice,
positivity hypothesis, or distinctness hypothesis.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Opposite

namespace ArithCoh.RelativeCanonical

variable {X : Scheme.{0}} (F : X.Modules)
  (p : Spec (CommRingCat.of ℂ) ⟶ X) {n : ℕ}

/-- Each coordinate of the genuine pulled rank frame is the genuine pullback
of the corresponding chart morphism to the structure-module unit. -/
theorem pointPullbackRankFrameIso_projection
    (U : X.Opens) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hpU : pU ≫ U.ι = p)
    (e : F.restrict U.ι ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (a : Fin n) :
    (pointPullbackRankFrameIso F p U pU hpU e).hom ≫
        freeSheafProjection (Spec (CommRingCat.of ℂ)).ringCatSheaf n a =
      ((Scheme.Modules.pullbackCongr hpU.symm).app F).hom ≫
        (Scheme.Modules.pullbackComp pU U.ι).inv.app F ≫
        (Scheme.Modules.pullback pU).map
          ((Scheme.Modules.restrictFunctorIsoPullback U.ι).inv.app F ≫
            e.hom ≫ freeSheafProjection U.toScheme.ringCatSheaf n a) ≫
        (pullbackUnitIso pU).hom := by
  simp only [pointPullbackRankFrameIso, Iso.trans_hom, Iso.app_hom,
    Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [pullbackObjFreeIso_projection]
  simp only [Functor.map_comp, Category.assoc]

/-- The existing tilde/Gamma coordinates extract this same sheaf projection
at the top open of the actual point scheme. -/
theorem geometricComplexRankPointFibreCoordinates_projection
    (U : X.Opens) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hpU : pU ≫ U.ι = p)
    (e : F.restrict U.ι ≅
      SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (v : GeometricComplexPointFibre F p) (a : Fin n) :
    geometricComplexRankPointFibreCoordinates F p U pU hpU e v a =
      geometricComplexUnitFibreIso.hom
        (((pointPullbackRankFrameIso F p U pU hpU e).hom ≫
          freeSheafProjection (Spec (CommRingCat.of ℂ)).ringCatSheaf n a).app
            ⊤ v) := by
  change
    (((moduleSpecΓFunctor (R := CommRingCat.of ℂ)).map
        (pointPullbackRankFrameIso F p U pU hpU e).hom ≫
      (geometricComplexFreeFibreIso n).hom) ≫
        ModuleCat.ofHom
          (LinearMap.proj a : (Fin n → ℂ) →ₗ[ℂ] ℂ)) v = _
  rw [Category.assoc, geometricComplexFreeFibreIso_projection,
    ← Functor.map_comp_assoc]
  rfl

/-- Before restriction to point-top, the original adjunction-unit section
has exactly the original p.app coefficient on every genuine chart subopen. -/
theorem pointPullbackRankFrameIso_unit_coordinate
    (U : X.Opens) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hpU : pU ≫ U.ι = p) (A : ModuleRankFrameOn F U n)
    (W : X.Opens) (hWU : W ≤ U) (s : Γ(F, W)) (a : Fin n) :
    ((pointPullbackRankFrameIso F p U pU hpU
        (rankFrameRestrictionIso A)).hom ≫
      freeSheafProjection (Spec (CommRingCat.of ℂ)).ringCatSheaf n a).app
        (p ⁻¹ᵁ W)
        (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F).app W s) =
      p.app W (A.e W hWU s a) := by
  subst p
  calc
    _ = pU.app (U.ι ⁻¹ᵁ W)
        (((rankFrameRestrictionIso A).hom ≫
          freeSheafProjection U.toScheme.ringCatSheaf n a).app
          (U.ι ⁻¹ᵁ W)
          (F.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s)) := by
      rw [pointPullbackRankFrameIso_projection]
      simpa only [Scheme.Modules.pullbackCongr, Iso.app_hom,
        eqToIso.hom, eqToHom_refl, Category.id_comp] using
        localCoordinateMorphismPullback_unit_section pU U.ι F
          ((rankFrameRestrictionIso A).hom ≫
            freeSheafProjection U.toScheme.ringCatSheaf n a) W s
    _ = (pU ≫ U.ι).app W (A.e W hWU s a) := by
      change pU.app (U.ι ⁻¹ᵁ W)
        ((freeSheafProjection U.toScheme.ringCatSheaf n a).val.app
          (op (U.ι ⁻¹ᵁ W))
          ((rankFrameRestrictionIso A).hom.val.app (op (U.ι ⁻¹ᵁ W))
            (F.presheaf.map (homOfLE (U.ι.image_preimage_le W)).op s))) = _
      rw [rankFrameRestrictionIso_projection_apply]
      rw [A.res W (U.ι ''ᵁ (U.ι ⁻¹ᵁ W)) hWU
        (U.ι.image_preimage_le W) s a]
      simp only [Scheme.Opens.ι_appIso, Iso.refl_hom]
      rfl

/-- All-subopen evaluation, first expressed using the original p.appLE.
The frame and the coordinate isomorphism are still defined on the whole U. -/
theorem geometricComplexRankPointFibreCoordinates_section_appLE
    (U : X.Opens) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hpU : pU ≫ U.ι = p) (A : ModuleRankFrameOn F U n)
    (W : X.Opens) (hWU : W ≤ U)
    (hpW : Set.range p ⊆ (W : Set X)) (s : Γ(F, W)) (a : Fin n) :
    geometricComplexRankPointFibreCoordinates F p U pU hpU
        (rankFrameRestrictionIso A)
        (geometricComplexPointSection F p W hpW s) a =
      (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv
        (p.appLE W ⊤ (fun x _ => hpW ⟨x, rfl⟩) (A.e W hWU s a)) := by
  let q := (pointPullbackRankFrameIso F p U pU hpU
    (rankFrameRestrictionIso A)).hom ≫
      freeSheafProjection (Spec (CommRingCat.of ℂ)).ringCatSheaf n a
  let η := (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app F
  let htop : ⊤ ≤ p ⁻¹ᵁ W := fun x _ => hpW ⟨x, rfl⟩
  have hq := ConcreteCategory.congr_hom
    ((Scheme.Modules.Hom.mapPresheaf q).naturality (homOfLE htop).op)
    (η.app W s)
  rw [geometricComplexRankPointFibreCoordinates_projection]
  change geometricComplexUnitFibreIso.hom
    (q.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map
      (homOfLE htop).op (η.app W s))) = _
  rw [show q.app ⊤ (((Scheme.Modules.pullback p).obj F).presheaf.map
      (homOfLE htop).op (η.app W s)) = _ from hq]
  change geometricComplexUnitFibreIso.hom
    ((Spec (CommRingCat.of ℂ)).presheaf.map (homOfLE htop).op
      (q.app (p ⁻¹ᵁ W) (η.app W s))) = _
  rw [show q.app (p ⁻¹ᵁ W) (η.app W s) = p.app W (A.e W hWU s a) from
    pointPullbackRankFrameIso_unit_coordinate F p U pU hpU A W hWU s a]
  rw [geometricComplexUnitFibreIso_hom_apply]
  rfl

/-- The original scalar restriction-to-point map is precisely the overlap
evaluation through the original factorization pW, including its topIso. -/
theorem pointAppLE_eq_overlapEvaluation
    (W : X.Opens) (pW : Spec (CommRingCat.of ℂ) ⟶ W.toScheme)
    (hpW : pW ≫ W.ι = p)
    (hp : Set.range p ⊆ (W : Set X)) :
    p.appLE W ⊤ (fun x _ => hp ⟨x, rfl⟩) = W.topIso.inv ≫ pW.appTop := by
  subst p
  have hι : W.ι.appLE W ⊤ W.ι_preimage_self.ge = W.topIso.inv := by
    rw [Scheme.Opens.ι_appLE, Scheme.Opens.topIso_inv]
    exact congrArg X.presheaf.map (Subsingleton.elim _ _)
  calc
    _ = W.ι.appLE W ⊤ W.ι_preimage_self.ge ≫ pW.appLE ⊤ ⊤ le_rfl :=
      (Scheme.Hom.appLE_comp_appLE pW W.ι W ⊤ ⊤
        W.ι_preimage_self.ge le_rfl).symm
    _ = W.topIso.inv ≫ pW.appTop := by
      rw [hι]
      congr 1

/-- The original whole-open rank coordinates evaluate every original
subopen section by exactly the same scalar map as the scalar transition API. -/
theorem geometricComplexRankPointFibreCoordinates_section
    (U : X.Opens) (pU : Spec (CommRingCat.of ℂ) ⟶ U.toScheme)
    (hpU : pU ≫ U.ι = p) (A : ModuleRankFrameOn F U n)
    (W : X.Opens) (hWU : W ≤ U)
    (pW : Spec (CommRingCat.of ℂ) ⟶ W.toScheme) (hpW : pW ≫ W.ι = p)
    (hp : Set.range p ⊆ (W : Set X)) (s : Γ(F, W)) (a : Fin n) :
    geometricComplexRankPointFibreCoordinates F p U pU hpU
        (rankFrameRestrictionIso A)
        (geometricComplexPointSection F p W hp s) a =
      (W.topIso.inv ≫ pW.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom (A.e W hWU s a) := by
  rw [geometricComplexRankPointFibreCoordinates_section_appLE F p U pU hpU
    A W hWU hp s a]
  rw [pointAppLE_eq_overlapEvaluation p W pW hpW hp]
  have hΓ : (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ)).inv =
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom :=
    (Iso.inv_eq_inv (StructureSheaf.globalSectionsIso (CommRingCat.of ℂ))
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).symm).2 rfl
  rw [hΓ]
  rfl

/-- The actual j-to-i matrix on the original geometric point fibre is the
original j-to-i section transition matrix evaluated through the same point.
The basis sections are those of A j itself; no independent basis is chosen. -/
theorem geometricComplexRankPointFrameMatrix_eq_evaluation
    {ι : Type} (U : ι → X.Opens) (A : ∀ i, ModuleRankFrameOn F (U i) n)
    (pU : ∀ i, Spec (CommRingCat.of ℂ) ⟶ (U i).toScheme)
    (hp : ∀ i, pU i ≫ (U i).ι = p)
    (i j : ι) (W : X.Opens) (hi : W ≤ U i) (hj : W ≤ U j)
    (pW : Spec (CommRingCat.of ℂ) ⟶ W.toScheme) (hpW : pW ≫ W.ι = p) :
    geometricComplexRankPointFrameMatrix F p U pU hp
        (fun k => rankFrameRestrictionIso (A k)) i j =
      (frameTransitionMatrix U A i j W hi hj).map
        ((W.topIso.inv ≫ pW.appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom) := by
  classical
  have hpRange : Set.range p ⊆ (W : Set X) := by
    rintro x ⟨y, rfl⟩
    rw [← hpW]
    exact (pW y).property
  ext a b
  let s : Γ(F, W) := ((A j).e W hj).symm (Pi.single b 1)
  let v : GeometricComplexPointFibre F p :=
    geometricComplexPointSection F p W hpRange s
  let cj := geometricComplexRankPointFibreCoordinates F p (U j) (pU j)
    (hp j) (rankFrameRestrictionIso (A j))
  have hjv : cj v = Pi.single b 1 := by
    ext k
    change geometricComplexRankPointFibreCoordinates F p (U j) (pU j)
      (hp j) (rankFrameRestrictionIso (A j))
      (geometricComplexPointSection F p W hpRange s) k = _
    rw [geometricComplexRankPointFibreCoordinates_section F p (U j) (pU j)
      (hp j) (A j) W hj pW hpW hpRange s k]
    change (W.topIso.inv ≫ pW.appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).hom
      (((A j).e W hj) (((A j).e W hj).symm (Pi.single b 1)) k) = _
    rw [LinearEquiv.apply_symm_apply]
    by_cases h : b = k <;> simp [Pi.single_apply, h]
  have hbasis : cj.symm (Pi.single b 1) = v := by
    apply cj.injective
    rw [LinearEquiv.apply_symm_apply, hjv]
  simp only [geometricComplexRankPointFrameMatrix_apply, Matrix.map_apply,
    frameTransitionMatrix_apply]
  change geometricComplexRankPointFibreCoordinates F p (U i) (pU i)
    (hp i) (rankFrameRestrictionIso (A i)) (cj.symm (Pi.single b 1)) a = _
  rw [hbasis]
  exact geometricComplexRankPointFibreCoordinates_section F p (U i) (pU i)
    (hp i) (A i) W hi pW hpW hpRange s a

end ArithCoh.RelativeCanonical
