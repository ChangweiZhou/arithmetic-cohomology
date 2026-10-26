import RequestProject.RelativeCanonical.OriginalRelativeAdjunctionLineCore
import RequestProject.Archimedean.OriginalAffineIdealUnitNormalization
import RequestProject.Archimedean.AffineTildePullbackSectionNormalization
import RequestProject.Archimedean.OriginalLinePullbackSectionRefinement
import RequestProject.SerreLambda.ExtGlobalConormalChartUnitCore
import RequestProject.SerreLambda.ExtConormalFrameGeneratorCore

/-! PRIVATE SOURCE / UNCOMPILED. Literal application of the ORIGINAL atlas
conormal chart to the original ideal pullback-unit section. The affine map,
quotient tensor map, isoSpec map and both restriction comparisons are retained.
No frame, conormal coordinate, scalar normalization or compatibility is supplied. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.ActualOmegaTensorRefinement
open scoped Classical TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction

section ExistingMapApplications
variable {X Y Z : Scheme.{0}}

/-- The top restriction of the ORIGINAL pullback unit. This is the original
restriction unit with only its final open-set restriction left visible. -/
private theorem originalConormalRestrictTop_unit
    (a : X ⟶ Y) [IsOpenImmersion a] (M : Y.Modules)
    (U : Y.Opens) (hU : ⊤ ≤ a ⁻¹ᵁ U) (s : Γ(M,U)) :
    ((Scheme.Modules.restrictFunctorIsoPullback a).inv.app M).app ⊤
      (pullbackSectionTop a M U hU s) =
    (M.restrict a).presheaf.map (homOfLE hU).op
      (M.presheaf.map (homOfLE (a.image_preimage_le U)).op s) := by
  rw [pullbackProjection_sectionTop, originalRestrictPullback_unit_section]

/-- The two original conormal units are the original composite unit. -/
private theorem originalConormalUnitTop_eq_composite
    (a : X ⟶ Y) [IsOpenImmersion a] (i : Y ⟶ Z) (M : Z.Modules)
    (U : Z.Opens) (hU : ⊤ ≤ (a ≫ i) ⁻¹ᵁ U) (s : Γ(M,U)) :
    ((Scheme.Modules.restrictFunctorIsoPullback a).inv.app
      ((Scheme.Modules.pullback i).obj M)).app ⊤
      (pullbackSectionTop a ((Scheme.Modules.pullback i).obj M) (i ⁻¹ᵁ U)
        hU (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app U s)) =
    (linePullbackIsoAux a i M).inv.app ⊤
      (pullbackSectionTop (a ≫ i) M U hU s) := by
  symm
  change ((Scheme.Modules.restrictFunctorIsoPullback a).inv.app _).app ⊤
    (((Scheme.Modules.pullbackComp a i).inv.app M).app ⊤
      (pullbackSectionTop (a ≫ i) M U hU s)) = _
  rw [pullbackProjection_sectionTop, pullbackComp_unit_section]
  rfl

variable (i : X ⟶ Y) [(immersionIdealSheaf i).IsQuasicoherent]
  (U : Y.Opens) (hU : IsAffineOpen U)

/-- The donor ideal-unit theorem is about the SAME original chart maps.
Only proof-irrelevant quasicoherence witnesses differ between the two owners. -/
private theorem originalConormalIdealTilde_eq :
    idealAffineTildeIso i U hU = originalIdealAffineTildeIso i U hU := by
  rfl

/-- Convert the existing inverse tilde-unit normalization to its forward
application on the actual fromSpec pullback section. -/
private theorem originalConormalIdealTilde_unit
    (x : RingHom.ker (i.app U).hom) :
    (idealAffineTildeIso i U hU).hom.app ⊤
      (((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app
        (immersionIdealSheaf i)).app ⊤
        (pullbackSectionTop hU.fromSpec (immersionIdealSheaf i) U
          hU.fromSpec_preimage_self.ge
          ((originalIdealSectionsIso i U).inv x))) =
    tilde.toOpen (ModuleCat.of Γ(Y,U) (RingHom.ker (i.app U).hom)) ⊤ x := by
  let I := immersionIdealSheaf i
  let J := ModuleCat.of Γ(Y,U) (RingHom.ker (i.app U).hom)
  let R := (Scheme.Modules.restrictFunctorComp hU.isoSpec.inv U.ι).app I
  let S := originalAffineSectionsLinearIso I U hU
  let e := originalIdealAffineTildeIso i U hU
  let s := (originalIdealSectionsIso i U).inv x
  let v := ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app I).app ⊤
    (pullbackSectionTop hU.fromSpec I U hU.fromSpec_preimage_self.ge s)
  have hv : S.hom (R.hom.app ⊤ v) = s := by
    dsimp only [v]
    rw [originalConormalRestrictTop_unit]
    dsimp only [S, R, originalAffineSectionsLinearIso, Iso.trans_hom,
      Scheme.Modules.restrictAppIso]
    simp only [Scheme.Modules.restrictFunctorComp_hom_app_app,
      Scheme.Modules.restrict_map, ConcreteCategory.comp_apply, Iso.refl_hom,
      CategoryTheory.Functor.mapIso_hom]
    change (I.presheaf.map _ ≫ I.presheaf.map _ ≫ I.presheaf.map _ ≫
      I.presheaf.map _ ≫ I.presheaf.map _) s = s
    simp only [← CategoryTheory.Functor.map_comp]
    have hmap : ∀ f : op U ⟶ op U, I.presheaf.map f s = s := fun f => by
      rw [Subsingleton.elim f (𝟙 _), CategoryTheory.Functor.map_id]
      rfl
    exact hmap _
  have he : S.hom (R.hom.app ⊤ (e.inv.app ⊤ (tilde.toOpen J ⊤ x))) = s := by
    exact congrArg (fun f => f x) (originalIdealAffineTildeIso_unit i U hU)
  have hve : v = e.inv.app ⊤ (tilde.toOpen J ⊤ x) := by
    apply (ConcreteCategory.bijective_of_isIso (R.hom.app ⊤)).1
    apply (ConcreteCategory.bijective_of_isIso S.hom).1
    exact hv.trans he.symm
  rw [originalConormalIdealTilde_eq]
  change e.hom.app ⊤ v = _
  rw [hve]
  have h := congrArg (fun f => f.app ⊤ (tilde.toOpen J ⊤ x)) e.inv_hom_id
  simpa only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply] using h

end ExistingMapApplications

section ActualAffineConormal
variable {B : Type} [CommRing B]

/-- The literal top pullback section is the actual adjunction unit at top. -/
private theorem pullbackSectionTop_top_unit {P Q : Scheme.{0}} (f : P ⟶ Q) (M : Q.Modules)
    (hW : ⊤ ≤ f ⁻¹ᵁ ⊤) (s : Γ(M, ⊤)) :
    pullbackSectionTop f M ⊤ hW s =
      ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).app ⊤ s := by
  unfold pullbackSectionTop
  have h : (homOfLE hW).op = 𝟙 (op (f ⁻¹ᵁ ⊤)) := Subsingleton.elim _ _
  rw [h, CategoryTheory.Functor.map_id]
  rfl

/-- Abstract top-section readback of a unit identity on tilde modules. -/
private theorem conormalUnitTop_apply_aux {R S : CommRingCat.{0}} (φ : R ⟶ S)
    (M : ModuleCat R) (N : ModuleCat S)
    (k : (Scheme.Modules.pullback (Spec.map φ)).obj (tilde M) ⟶ tilde N)
    (k₀ : M ⟶ (ModuleCat.restrictScalars φ.hom).obj N)
    (hk : ArithCoh.SerreLambda.affineTildeGeometricUnit φ M ≫
        (moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars φ.hom).map k ≫
        (ModuleCat.restrictScalars φ.hom).map (tilde.isoTop (R := S) N).inv = k₀)
    (x : M) :
    k.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
      (tilde M)).app ⊤ ((tilde.isoTop (R := R) M).hom x)) =
      (tilde.isoTop (R := S) N).hom (k₀ x) := by
  have hx := ConcreteCategory.congr_hom hk x
  change (tilde.isoTop (R := S) N).inv
    (k.app ⊤ (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app
      (tilde M)).app ⊤ ((tilde.isoTop (R := R) M).hom x))) = k₀ x at hx
  apply (ConcreteCategory.bijective_of_isIso (tilde.isoTop (R := S) N).inv).1
  simpa only [← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply] using hx

private theorem originalAffineIdealConormal_unit (J : Ideal B) (x : J) :
    (affineIdealPullbackConormalIso J).hom.app ⊤
      (pullbackSectionTop (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
        (tilde (ModuleCat.of B J)) ⊤ (by simp)
        (tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B J) ⊤ x)) =
    tilde.toOpen (R := CommRingCat.of (B ⧸ J)) (ModuleCat.of (B ⧸ J) J.Cotangent) ⊤ (J.toCotangent x) := by
  rw [pullbackSectionTop_top_unit]
  exact conormalUnitTop_apply_aux (CommRingCat.ofHom (Ideal.Quotient.mk J))
    (ModuleCat.of B J) (ModuleCat.of (B ⧸ J) J.Cotangent)
    (affineIdealPullbackConormalIso J).hom (ArithCoh.SerreLambda.conormalClassHom J)
    (ArithCoh.SerreLambda.affineIdealPullbackConormalIso_unit J) x

private theorem originalAffineSourceConormal_unit
    {B A : CommRingCat.{0}} (φ : B ⟶ A) (hφ : Function.Surjective φ.hom)
    (x : RingHom.ker φ.hom) :
    (affineSourceConormalIso φ hφ).hom.app ⊤
      (pullbackSectionTop (Spec.map φ) (tilde (ModuleCat.of B (RingHom.ker φ.hom)))
        ⊤ (by simp) (tilde.toOpen (R := B) (ModuleCat.of B (RingHom.ker φ.hom)) ⊤ x)) =
    pullbackSectionTop
      (Spec.map (CommRingCat.ofHom (affineQuotientEquiv φ hφ).toRingHom))
      (tilde (ModuleCat.of (B ⧸ RingHom.ker φ.hom) (RingHom.ker φ.hom).Cotangent))
      ⊤ (by simp)
      (tilde.toOpen (R := CommRingCat.of (B ⧸ RingHom.ker φ.hom))
        (ModuleCat.of (B ⧸ RingHom.ker φ.hom)
        (RingHom.ker φ.hom).Cotangent) ⊤ ((RingHom.ker φ.hom).toCotangent x)) := by
  rw [pullbackSectionTop_top_unit, pullbackSectionTop_top_unit]
  exact ArithCoh.SerreLambda.affineSourceConormalIso_generator φ hφ x

variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
  [(immersionIdealSheaf i).IsQuasicoherent] (U : Y.Opens) (hU : IsAffineOpen U)

/-- Apply the ORIGINAL conormal affine-Spec map to its original ideal unit. -/
private theorem originalConormalAffineSpec_unit
    (x : RingHom.ker (i.app U).hom) :
    (conormalAffineSpecIso i U hU).hom.app ⊤
      ((linePullbackIsoAux (hU.preimage i).fromSpec i (immersionIdealSheaf i)).inv.app ⊤
        (pullbackSectionTop ((hU.preimage i).fromSpec ≫ i)
          (immersionIdealSheaf i) U (by
            rw [Scheme.Hom.comp_preimage]; exact (hU.preimage i).fromSpec_preimage_self.ge)
          ((originalIdealSectionsIso i U).inv x))) =
    pullbackSectionTop
      (Spec.map (CommRingCat.ofHom
        (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))
      (tilde (ModuleCat.of (Γ(Y,U) ⧸ RingHom.ker (i.app U).hom)
        (RingHom.ker (i.app U).hom).Cotangent)) ⊤ (by simp)
      (tilde.toOpen (R := CommRingCat.of (Γ(Y,U) ⧸ RingHom.ker (i.app U).hom))
        (ModuleCat.of (Γ(Y,U) ⧸ RingHom.ker (i.app U).hom)
        (RingHom.ker (i.app U).hom).Cotangent) ⊤
        ((RingHom.ker (i.app U).hom).toCotangent x)) := by
  let I := immersionIdealSheaf i
  let g := (hU.preimage i).fromSpec
  let s := (originalIdealSectionsIso i U).inv x
  have hg := ArithCoh.SerreLambda.conormalAffineSpecIso_generator_proof i U hU x
  have hA := ConcreteCategory.congr_hom
    (ArithCoh.SerreLambda.affinePullbackUnit_originalSections_inv
      ((Scheme.Modules.pullback i).obj I) (i ⁻¹ᵁ U) (hU.preimage i))
    (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app I).app U s)
  have key : (linePullbackIsoAux g i I).inv.app ⊤
      (pullbackSectionTop (g ≫ i) I U (by
        rw [Scheme.Hom.comp_preimage]; exact (hU.preimage i).fromSpec_preimage_self.ge) s) =
      (ArithCoh.SerreLambda.affineSpecSectionsIso (immersionConormalSheaf i) (i ⁻¹ᵁ U)
        (hU.preimage i)).inv
        (((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app I).app U s) := by
    rw [← originalConormalUnitTop_eq_composite g i I U _ s]
    refine Eq.trans ?_ hA
    unfold pullbackSectionTop
    have hm : (homOfLE ((hU.preimage i).fromSpec_preimage_self.ge)).op =
        (eqToHom (hU.preimage i).fromSpec_preimage_self.symm).op := Subsingleton.elim _ _
    rw [hm]
    rfl
  rw [key, pullbackSectionTop_top_unit]
  exact hg

end ActualAffineConormal

section OriginalArithmeticAtlas
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (k : C.regularImmersion.ι)
local instance : IsClosedImmersion C.embedding := C.closed
local instance : (immersionIdealSheaf C.embedding).IsQuasicoherent :=
  immersionIdealSheaf_isQuasicoherent_of_isClosedImmersion C.embedding
local notation "A" => C.regularImmersion
local notation "U" => (A).U k
local notation "V" => conormalCover C k
local notation "I" => immersionIdealSheaf C.embedding
local notation "F" => immersionConormalSheaf C.embedding

/-- The literal original ideal section, then original embedding unit, then
actual top restriction. Its definition has no chart or conormal normalization. -/
def originalArithmeticConormalUnitTop (x : (A).ideal k) : Γ((F).restrict (V).ι, ⊤) :=
  ((Scheme.Modules.restrictFunctorIsoPullback (V).ι).inv.app F).app ⊤
    (pullbackSectionTop (V).ι F V (by simp)
      (((Scheme.Modules.pullbackPushforwardAdjunction C.embedding).unit.app I).app U
        ((originalIdealSectionsIso C.embedding U).inv x)))

/-- Explicit restriction version for the existing original frame-coordinate
readback. No second pullback unit is silently identified with restriction. -/
theorem originalArithmeticConormalUnitTop_restriction (x : (A).ideal k) :
    originalArithmeticConormalUnitTop C k x =
    ((F).restrict (V).ι).presheaf.map (homOfLE (show ⊤ ≤ (V).ι ⁻¹ᵁ V by simp)).op
      ((F).presheaf.map (homOfLE ((V).ι.image_preimage_le V)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction C.embedding).unit.app I).app U
          ((originalIdealSectionsIso C.embedding U).inv x))) :=
  originalConormalRestrictTop_unit (V).ι F V (by simp) _

/-- The ORIGINAL atlas chart sends the ORIGINAL conormal unit to the class
of the SAME arithmetic ideal element, pulled through the actual source chart. -/
theorem originalArithmeticGlobalConormalChart_unit (x : (A).ideal k) :
    ((A).globalConormalChartIso k).hom.app ⊤ (originalArithmeticConormalUnitTop C k x) =
    pullbackSectionTop ((A).sourceChartMap k) ((A).quotientConormalSheaf k) ⊤ (by simp)
      (tilde.toOpen (ModuleCat.of ((A).quotientRing k) ((A).conormal k)) ⊤
        (((A).ideal k).toCotangent x)) := by
  have hm : ∀ f g : (op (V : C.X.Opens) ⟶ op ((V).ι ''ᵁ ⊤)),
      (F).presheaf.map f = (F).presheaf.map g := fun f g => by rw [Subsingleton.elim f g]
  have hL : originalArithmeticConormalUnitTop C k x =
      (F).presheaf.map (eqToHom (V).ι_image_top).op
        (ArithCoh.SerreLambda.immersionConormalClassSection C.embedding U x) := by
    rw [originalArithmeticConormalUnitTop_restriction, Scheme.Modules.restrict_map]
    exact (ConcreteCategory.comp_apply _ _ _).symm.trans (ConcreteCategory.congr_hom
      ((CategoryTheory.Functor.map_comp _ _ _).symm.trans (hm _ _)) _)
  rw [hL, pullbackSectionTop_top_unit]
  exact ArithCoh.SerreLambda.globalConormalChartIso_class_proof C.regularImmersion k x

end OriginalArithmeticAtlas
end ArithCoh.Faltings.RiemannRochConstruction
