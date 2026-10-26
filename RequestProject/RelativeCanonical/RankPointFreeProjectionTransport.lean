module

public import RequestProject.RelativeCanonical.RankFrameRestrictionIso
public import RequestProject.RelativeCanonical.PullbackUnit

set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 400000

/-!
# The actual finite-free comparisons preserve coordinate projections

UNCOMPILED SOURCE-ONLY AUXILIARY; no acceptance claim.

Every projection below is the literal original biproductIso inverse followed
by the original product projection. The generic comparison calculations
specialize to the same pullbackObjFreeIso and rankFrameRestrictionIso used
in the independently defined point coordinates. No new frame, basis, scalar
evaluation, or comparison hypothesis is supplied.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

namespace ArithCoh.RelativeCanonical

section CoproductProjectionNormalization

universe uC vC uD vD uI
variable {C : Type uC} [Category.{vC} C] [HasZeroMorphisms C]
variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
variable {I : Type uI}

@[reassoc]
theorem sigmaι_biproductProjection
    [DecidableEq I] (f : I → C) [HasBiproduct f] (b a : I) :
    Sigma.ι f b ≫ ((biproductIso f).inv ≫ Pi.π f a) =
      if h : b = a then eqToHom (congrArg f h) else 0 := by
  have hι :
      Sigma.ι f b ≫
          ((biproduct.isColimit f).coconePointUniqueUpToIso
            (colimit.isColimit (Discrete.functor f))).inv =
        biproduct.ι f b :=
    IsColimit.comp_coconePointUniqueUpToIso_inv
      (biproduct.isColimit f) (colimit.isColimit (Discrete.functor f))
      (Discrete.mk b)
  have hπ :
      ((limit.isLimit (Discrete.functor f)).conePointUniqueUpToIso
          (biproduct.isLimit f)).inv ≫ Pi.π f a =
        biproduct.π f a :=
    IsLimit.conePointUniqueUpToIso_inv_comp
      (limit.isLimit (Discrete.functor f)) (biproduct.isLimit f)
      (Discrete.mk a)
  simp only [biproductIso, Iso.trans_inv, Category.assoc]
  rw [hπ, ← Category.assoc, hι]
  exact biproduct.ι_π f b a

/-- The forward comparison preserves the actual projections. Only preservation
of zero morphisms is needed here, not preservation of coproducts. -/
theorem sigmaComparison_biproductProjection
    (G : C ⥤ D) [G.PreservesZeroMorphisms]
    (f : I → C) [HasBiproduct f]
    [HasBiproduct (fun b => G.obj (f b))] (a : I) :
    sigmaComparison G f ≫ G.map ((biproductIso f).inv ≫ Pi.π f a) =
      (biproductIso (fun b => G.obj (f b))).inv ≫
        Pi.π (fun b => G.obj (f b)) a := by
  classical
  refine Sigma.hom_ext _ _ (fun b => ?_)
  rw [ι_comp_sigmaComparison_assoc, ← G.map_comp]
  by_cases h : b = a
  · subst b
    simp [sigmaι_biproductProjection]
  · simp [sigmaι_biproductProjection, h]

/-- Inverting the actual comparison gives its projection-normalized inverse. -/
theorem inv_sigmaComparison_biproductProjection
    (G : C ⥤ D) [G.PreservesZeroMorphisms]
    (f : I → C) [HasBiproduct f]
    [HasBiproduct (fun b => G.obj (f b))]
    [IsIso (sigmaComparison G f)] (a : I) :
    inv (sigmaComparison G f) ≫
        ((biproductIso (fun b => G.obj (f b))).inv ≫
          Pi.π (fun b => G.obj (f b)) a) =
      G.map ((biproductIso f).inv ≫ Pi.π f a) := by
  apply (IsIso.inv_comp_eq (sigmaComparison G f)).2
  exact (sigmaComparison_biproductProjection G f a).symm

/-- Coordinatewise maps commute with these same categorical projections. -/
theorem sigmaMap_biproductProjection
    (f g : I → C) [HasBiproduct f] [HasBiproduct g]
    (p : ∀ b, f b ⟶ g b) (a : I) :
    CategoryTheory.Limits.Sigma.map p ≫ ((biproductIso g).inv ≫ Pi.π g a) =
      ((biproductIso f).inv ≫ Pi.π f a) ≫ p a := by
  classical
  refine Sigma.hom_ext _ _ (fun b => ?_)
  rw [Sigma.ι_map_assoc]
  by_cases h : b = a
  · subst b
    simp [sigmaι_biproductProjection, sigmaι_biproductProjection_assoc]
  · simp [sigmaι_biproductProjection, sigmaι_biproductProjection_assoc, h]

/-- The inverse coproduct comparison followed by the actual summand
isomorphisms preserves the original projections with exactly those isomorphisms. -/
theorem sigmaComparisonIso_biproductProjection
    (G : C ⥤ D) [G.PreservesZeroMorphisms]
    (f : I → C) [HasBiproduct f]
    [HasBiproduct (fun b => G.obj (f b))]
    [IsIso (sigmaComparison G f)]
    [HasCoproductsOfShape I D]
    (g : I → D) [HasBiproduct g]
    (e : ∀ b, G.obj (f b) ≅ g b) (a : I) :
    ((asIso (sigmaComparison G f)).symm ≪≫ Sigma.mapIso e).hom ≫
        ((biproductIso g).inv ≫ Pi.π g a) =
      G.map ((biproductIso f).inv ≫ Pi.π f a) ≫ (e a).hom := by
  change
    (inv (sigmaComparison G f) ≫ CategoryTheory.Limits.Sigma.map (fun b => (e b).hom)) ≫
        ((biproductIso g).inv ≫ Pi.π g a) =
      G.map ((biproductIso f).inv ≫ Pi.π f a) ≫ (e a).hom
  rw [Category.assoc, sigmaMap_biproductProjection,
    ← Category.assoc, inv_sigmaComparison_biproductProjection]

end CoproductProjectionNormalization

/-- The canonical free-sheaf pullback comparison preserves each original
coordinate projection, with its actual structure-module comparison. -/
theorem pullbackObjFreeIso_projection {T Y : Scheme.{0}}
    (f : T ⟶ Y) (n : ℕ) (a : Fin n) :
    (SheafOfModules.pullbackObjFreeIso f.toRingCatSheafHom (Fin n)).hom ≫
        freeSheafProjection T.ringCatSheaf n a =
      (Scheme.Modules.pullback f).map
          (freeSheafProjection Y.ringCatSheaf n a) ≫
        (pullbackUnitIso f).hom := by
  letI : HasFiniteBiproducts Y.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  letI : HasFiniteBiproducts T.Modules := HasFiniteBiproducts.of_hasFiniteProducts
  exact sigmaComparisonIso_biproductProjection (Scheme.Modules.pullback f)
    (fun _ : Fin n => SheafOfModules.unit Y.ringCatSheaf)
    (fun _ : Fin n => SheafOfModules.unit T.ringCatSheaf)
    (fun _ => pullbackUnitIso f) a

variable {X : Scheme.{0}} {F : X.Modules} {U : X.Opens} {n : ℕ}

local instance rankPointProjectionOverWeakSheafify (V : X.Opens) :
    HasWeakSheafify ((Opens.grothendieckTopology X).over V) AddCommGrpCat.{0} :=
  HasSheafify.isRightAdjoint

local instance rankPointProjectionOverLocallyBijective (V : X.Opens) :
    ((Opens.grothendieckTopology X).over V).WEqualsLocallyBijective AddCommGrpCat.{0} :=
  inferInstance

/-- The actual reverse rank frame followed by its original coordinate
projection is the transport of the original over-site coordinate morphism. -/
theorem rankFrameRestrictionIso_projection (A : ModuleRankFrameOn F U n)
    (a : Fin n) :
    (rankFrameRestrictionIso A).hom ≫
        freeSheafProjection U.toScheme.ringCatSheaf n a =
      ((Scheme.Modules.overFunctorEquiv U).app F).inv ≫
        (Scheme.Modules.overEquiv U).functor.map
          ((rankFrameOverIso A).hom ≫
            freeSheafProjection (X.ringCatSheaf.over U) n a) ≫
        (U.sheafOfModulesEquivOverUnit X.ringCatSheaf).hom := by
  let E := Scheme.Modules.overEquiv U
  let P := SheafOfModules.unit (X.ringCatSheaf.over U)
  let Q := SheafOfModules.unit U.toScheme.ringCatSheaf
  let η : E.functor.obj P ≅ Q := U.sheafOfModulesEquivOverUnit X.ringCatSheaf
  letI : HasFiniteBiproducts (SheafOfModules (X.ringCatSheaf.over U)) :=
    HasFiniteBiproducts.of_hasFiniteProducts
  letI : HasFiniteBiproducts U.toScheme.Modules :=
    HasFiniteBiproducts.of_hasFiniteProducts
  have h := sigmaComparisonIso_biproductProjection E.functor
    (fun _ : Fin n => P) (fun _ : Fin n => Q) (fun _ => η) a
  change
    ((asIso (sigmaComparison E.functor (fun _ : Fin n => P))).symm ≪≫
      Sigma.mapIso (fun _ : Fin n => η)).hom ≫
        freeSheafProjection U.toScheme.ringCatSheaf n a =
      E.functor.map (freeSheafProjection (X.ringCatSheaf.over U) n a) ≫
        η.hom at h
  simpa only [rankFrameRestrictionIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.map_comp, Category.assoc] using
    congrArg
      (fun z => ((Scheme.Modules.overFunctorEquiv U).app F).inv ≫
        E.functor.map (rankFrameOverIso A).hom ≫ z) h

/-- Before transport to the open scheme, each actual coordinate morphism
is exactly the supplied original all-subopen coordinate. -/
theorem rankFrameOverIso_projection_apply (A : ModuleRankFrameOn F U n)
    (W : X.Opens) (hW : W ≤ U) (s : Γ(F, W)) (a : Fin n) :
    ((rankFrameOverIso A).hom ≫
      freeSheafProjection (X.ringCatSheaf.over U) n a).val.app
        (op (Over.mk (homOfLE hW))) s = A.e W hW s a := by
  let R := (X.ringCatSheaf.over U).val.obj (op (Over.mk (homOfLE hW)))
  let e := freeSheafEvaluationIso (X.ringCatSheaf.over U) n
    (op (Over.mk (homOfLE hW)))
  have hlinear : e.hom.hom.comp e.inv.hom =
      (LinearMap.id : (Fin n → R) →ₗ[R] (Fin n → R)) :=
    congrArg
      (fun f : ModuleCat.of R (Fin n → R) ⟶ ModuleCat.of R (Fin n → R) => f.hom)
      e.inv_hom_id
  have hcancel (v : Fin n → R) : e.hom.hom (e.inv.hom v) = v :=
    LinearMap.congr_fun hlinear v
  change (freeSheafProjection (X.ringCatSheaf.over U) n a).val.app
      (op (Over.mk (homOfLE hW)))
      ((rankFrameOverIso A).hom.val.app (op (Over.mk (homOfLE hW))) s) = _
  rw [← freeSheafEvaluationIso_apply_projection]
  change e.hom.hom (e.inv.hom (A.e W hW s)) a = _
  exact congrArg (fun v : Fin n → R => v a) (hcancel (A.e W hW s))

/-- The actual reverse frame has the original coordinate on every open of
its actual chart scheme, with the original scalar restriction isomorphism. -/
theorem rankFrameRestrictionIso_projection_apply (A : ModuleRankFrameOn F U n)
    (V : U.toScheme.Opens) (s : Γ(F, U.ι ''ᵁ V)) (a : Fin n) :
    (freeSheafProjection U.toScheme.ringCatSheaf n a).val.app (op V)
        ((rankFrameRestrictionIso A).hom.val.app (op V) s) =
      (U.ι.appIso V).hom
        (A.e (U.ι ''ᵁ V) (U.ι_image_le V) s a) := by
  have h := congrArg
    (fun q : F.restrict U.ι ⟶ SheafOfModules.unit U.toScheme.ringCatSheaf =>
      q.val.app (op V) s)
    (rankFrameRestrictionIso_projection A a)
  change (freeSheafProjection U.toScheme.ringCatSheaf n a).val.app (op V)
      ((rankFrameRestrictionIso A).hom.val.app (op V) s) = _ at h
  rw [h]
  simp only [Scheme.Opens.ι_appIso, Iso.refl_hom]
  change
    ((rankFrameOverIso A).hom ≫
      freeSheafProjection (X.ringCatSheaf.over U) n a).val.app
        (op (Over.mk (homOfLE (U.ι_image_le V)))) s =
      A.e (U.ι ''ᵁ V) (U.ι_image_le V) s a
  exact rankFrameOverIso_projection_apply A (U.ι ''ᵁ V) (U.ι_image_le V) s a

end ArithCoh.RelativeCanonical
