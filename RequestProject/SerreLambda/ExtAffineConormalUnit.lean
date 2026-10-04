module

public import RequestProject.SerreLambda.ExtConormalSourceRestriction
public import RequestProject.SerreLambda.ExtIdealChartRestriction

/-! The existing quotient conormal chart comparison commutes with actual
restriction. The coefficient map is the literal induced map on I/I². -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace TensorProduct
open scoped ChangeOfRings

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

variable {X Y : Scheme.{0}} (i : X ⟶ Y) {U V : Y.Opens} (h : V ≤ U)

/-- The actual quotient restriction square, before source-ring identification. -/
theorem conormalQuotientSpec_square :
    Spec.map (CommRingCat.ofHom (immersionQuotientRestriction i h)) ≫
        Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker (i.app U).hom))) =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (RingHom.ker (i.app V).hom))) ≫
        Spec.map (Y.presheaf.map (homOfLE h).op) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

/-- The canonical Comp/Congr/Comp comparison for the actual quotient square. -/
def conormalQuotientPullbackComparison (M : (Spec Γ(Y, U)).Modules) :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
      (immersionQuotientRestriction i h)))).obj
        ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
          (Ideal.Quotient.mk (RingHom.ker (i.app U).hom))))).obj M) ≅
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
      (Ideal.Quotient.mk (RingHom.ker (i.app V).hom))))).obj
        ((Scheme.Modules.pullback (Spec.map (Y.presheaf.map (homOfLE h).op))).obj M) :=
  (Scheme.Modules.pullbackComp _ _).app M ≪≫
    (Scheme.Modules.pullbackCongr (conormalQuotientSpec_square i h)).app M ≪≫
    (Scheme.Modules.pullbackComp _ _).symm.app M

/-- The actual conormal restriction as a morphism into restricted scalars. -/
def conormalRestrictionHom :
    ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
        (RingHom.ker (i.app U).hom).Cotangent ⟶
      (ModuleCat.restrictScalars (immersionQuotientRestriction i h)).obj
        (ModuleCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom)
          (RingHom.ker (i.app V).hom).Cotangent) :=
  ModuleCat.semilinearMapAddEquiv _ _ _ (immersionConormalRestriction i h)

/-- Tensor linearization of the literal Ideal.mapCotangent map. -/
def conormalBaseChangeMap :
    (ModuleCat.extendScalars (immersionQuotientRestriction i h)).obj
        (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
          (RingHom.ker (i.app U).hom).Cotangent) ⟶
      ModuleCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom)
        (RingHom.ker (i.app V).hom).Cotangent :=
  ((ModuleCat.extendRestrictScalarsAdj (immersionQuotientRestriction i h)).homEquiv _ _).symm
    (conormalRestrictionHom i h)

/-- The quotient-chart sheaf map induced independently by actual conormal restriction. -/
def conormalTildeBaseChangeMap :
    (Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom
      (immersionQuotientRestriction i h)))).obj
        (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
          (RingHom.ker (i.app U).hom).Cotangent)) ⟶
      tilde (ModuleCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom)
        (RingHom.ker (i.app V).hom).Cotangent) :=
  (affineTildePullbackIso (CommRingCat.ofHom (immersionQuotientRestriction i h))).hom.app _ ≫
    (tilde.functor (CommRingCat.of (Γ(Y, V) ⧸ RingHom.ker (i.app V).hom))).map
      (conormalBaseChangeMap i h)

/-- The literal class map with its quotient scalar action made explicit. -/
def conormalClassHom {B : Type} [CommRing B] (I : Ideal B) :
    ModuleCat.of B I ⟶ (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).obj
      (ModuleCat.of (B ⧸ I) I.Cotangent) :=
  ModuleCat.semilinearMapAddEquiv _ _ _
    (show I →ₛₗ[Ideal.Quotient.mk I] I.Cotangent from
      { toFun := I.toCotangent
        map_add' := I.toCotangent.map_add
        map_smul' := fun r x => by
          rw [I.toCotangent.map_smul]
          exact (algebraMap_smul (B ⧸ I) r (I.toCotangent x)).symm })

/-- An opaque outer-hom formula for the existing quotient conormal comparison. -/
theorem affineIdealPullbackConormalIso_hom {B : Type} [CommRing B] (I : Ideal B) :
    (affineIdealPullbackConormalIso I).hom =
      (affineTildePullbackIso (CommRingCat.ofHom (Ideal.Quotient.mk I))).hom.app
          (ModuleCat.of B I) ≫
        (tilde.functor (CommRingCat.of (B ⧸ I))).map
          (quotientTensorConormalEquivOverQuotient I).toModuleIso.hom := rfl

theorem conormalTildeIsoTop_naturality {R : CommRingCat.{0}}
    {M N : ModuleCat R} (a : M ⟶ N) :
    (moduleSpecΓFunctor (R := R)).map ((tilde.functor R).map a) ≫ (tilde.isoTop N).inv =
      (tilde.isoTop M).inv ≫ a :=
  (tilde.toTildeΓNatIso (R := R)).inv.naturality a

/-- The existing conormal comparison sends its actual geometric unit to the
literal quotient map of the ideal module. -/
theorem affineIdealPullbackConormalIso_unit {B : Type} [CommRing B]
    (I : Ideal B) :
    affineTildeGeometricUnit (CommRingCat.ofHom (Ideal.Quotient.mk I))
        (ModuleCat.of B I) ≫
      (moduleSpecΓFunctor (R := CommRingCat.of (B ⧸ I)) ⋙ ModuleCat.restrictScalars
        (Ideal.Quotient.mk I)).map (affineIdealPullbackConormalIso I).hom ≫
      (ModuleCat.restrictScalars (Ideal.Quotient.mk I)).map
        (tilde.isoTop (R := CommRingCat.of (B ⧸ I)) (ModuleCat.of (B ⧸ I) I.Cotangent)).inv =
      conormalClassHom I := by
  let q := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let K := ModuleCat.of B I
  let T := (ModuleCat.extendScalars q.hom).obj K
  let C := ModuleCat.of (B ⧸ I) I.Cotangent
  let e : T ≅ C := (quotientTensorConormalEquivOverQuotient I).toModuleIso
  let F := ModuleCat.restrictScalars q.hom
  let G := moduleSpecΓFunctor (R := CommRingCat.of (B ⧸ I))
  have hn := conormalTildeIsoTop_naturality e.hom
  rw [affineIdealPullbackConormalIso_hom]
  rw [Functor.map_comp, Category.assoc]
  simp only [Functor.comp_map]
  rw [← Functor.map_comp, hn, Functor.map_comp]
  trans (ModuleCat.extendRestrictScalarsAdj q.hom).unit.app K ≫ F.map e.hom
  · simpa only [Functor.comp_map, Category.assoc] using
      congrArg (fun a => a ≫ F.map e.hom) (affineTildePullbackIso_unit q K)
  · apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change quotientTensorConormalEquiv I (1 ⊗ₜ[B] x) = I.toCotangent x
    exact (quotientTensorConormalEquiv_generator I 1 x).trans (by simp)

end ArithCoh.SerreLambda
