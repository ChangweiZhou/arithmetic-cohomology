import RequestProject.RelativeCanonical.OriginalRelativeAdjunctionLineCore
import RequestProject.Archimedean.OriginalAffineIdealUnitNormalization
import RequestProject.Archimedean.AffineTildePullbackSectionNormalization
import RequestProject.Archimedean.OriginalLinePullbackSectionRefinement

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

private theorem originalAffineIdealConormal_unit (J : Ideal B) (x : J) :
    (affineIdealPullbackConormalIso J).hom.app ⊤
      (pullbackSectionTop (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)))
        (tilde (ModuleCat.of B J)) ⊤ (by simp)
        (tilde.toOpen (R := CommRingCat.of B) (ModuleCat.of B J) ⊤ x)) =
    tilde.toOpen (R := CommRingCat.of (B ⧸ J)) (ModuleCat.of (B ⧸ J) J.Cotangent) ⊤ (J.toCotangent x) := by
  change ((tilde.functor (CommRingCat.of (B ⧸ J))).map
    (quotientTensorConormalEquivOverQuotient J).toModuleIso.hom).app ⊤
      (((affineTildePullbackIso (CommRingCat.ofHom (Ideal.Quotient.mk J))).hom.app
        (ModuleCat.of B J)).app ⊤ _) = _
  rw [affineTildePullbackIso_sectionTop]
  have h := congrArg (fun f => f ((1 : B ⧸ J) ⊗ₜ[B] x))
    (tilde.toOpen_map_app (quotientTensorConormalEquivOverQuotient J).toModuleIso.hom ⊤)
  change _ = tilde.toOpen (R := CommRingCat.of (B ⧸ J)) (ModuleCat.of (B ⧸ J) J.Cotangent) ⊤
    (quotientTensorConormalEquiv J ((1 : B ⧸ J) ⊗ₜ[B] x)) at h
  simpa only [← map_one (Ideal.Quotient.mk J),
    quotientTensorConormalEquiv_generator, one_smul] using h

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
  dsimp only [affineSourceConormalIso, Iso.trans_hom, Iso.app_hom,
    Iso.symm_hom, Functor.mapIso_hom, Scheme.Modules.Hom.comp_app]
  rw [pullbackSectionTop_congr, pullbackSectionTop_comp,
    pullbackSectionTop_map, originalAffineIdealConormal_unit]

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
  let M := immersionIdealSheaf i
  let g := (hU.preimage i).fromSpec
  let a := Spec.map (i.app U)
  let t := (Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).symm.app M ≪≫
    idealAffineTildeIso i U hU
  have hsquare : g ≫ i = a ≫ hU.fromSpec := by
    simpa only [g, a, Scheme.Hom.appLE_eq_app] using
      (IsAffineOpen.SpecMap_appLE_fromSpec i hU (hU.preimage i) le_rfl).symm
  have ht : t.hom.app ⊤
      (pullbackSectionTop hU.fromSpec M U hU.fromSpec_preimage_self.ge
        ((originalIdealSectionsIso i U).inv x)) =
      tilde.toOpen (ModuleCat.of Γ(Y,U) (RingHom.ker (i.app U).hom)) ⊤ x :=
    originalConormalIdealTilde_unit i U hU x
  dsimp only [conormalAffineSpecIso, linePullbackIsoAux, Iso.trans_hom,
    Iso.trans_inv, Iso.app_hom, Iso.app_inv, Iso.symm_hom,
    Functor.mapIso_hom, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply]
  simp only [← Scheme.Modules.Hom.comp_app, Iso.inv_hom_id_app,
    Iso.inv_hom_id, Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  change (affineSourceConormalIso (i.app U) (i.app_surjective U hU)).hom.app ⊤
    (((Scheme.Modules.pullback a).map t.hom).app ⊤
      (((Scheme.Modules.pullbackComp a hU.fromSpec).inv.app M).app ⊤
        (((Scheme.Modules.pullbackCongr hsquare).hom.app M).app ⊤ _))) = _
  rw [pullbackSectionTop_congr, pullbackSectionTop_comp,
    pullbackSectionTop_map, ht, originalAffineSourceConormal_unit]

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
  let hV := ((A).affine k).preimage C.embedding
  let a := hV.isoSpec.hom
  let g := hV.fromSpec
  let b := Spec.map (CommRingCat.ofHom ((A).quotientRingEquiv k).toRingHom)
  let Q := (A).quotientConormalSheaf k
  let e : (F).restrict g ≅ (Scheme.Modules.pullback b).obj Q :=
    conormalAffineSpecIso C.embedding U ((A).affine k)
  have hj : (V).ι = a ≫ g := by
    simp only [a, g, IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc]
  have hQ : (V).ι ≫ C.embedding = a ≫ (g ≫ C.embedding) := by
    rw [hj, Category.assoc]
  let R := lineRestrictionIsoAux a g (V).ι hj F
  let D := R ≪≫ (Scheme.Modules.restrictFunctorIsoPullback a).app ((F).restrict g)
  have hR : ((Scheme.Modules.restrictFunctorCongr hj.symm).inv.app F ≫
      (Scheme.Modules.restrictFunctorComp a g).hom.app F) = R.hom := by
    apply Scheme.Modules.hom_ext
    intro W
    simp only [R, lineRestrictionIsoAux, Iso.trans_hom, Iso.app_hom,
      Scheme.Modules.Hom.comp_app,
      Scheme.Modules.restrictFunctorCongr_inv_app_app,
      Scheme.Modules.restrictFunctorCongr_hom_app_app]
  have he : ((A).globalConormalChartIso k).hom = D.hom ≫
      (Scheme.Modules.pullback a).map e.hom ≫
      (Scheme.Modules.pullbackComp a b).hom.app Q := by
    dsimp only [RegularImmersionAtlas.globalConormalChartIso, D, R,
      lineRestrictionIsoAux, Iso.trans_hom, Iso.app_hom, Iso.symm_hom,
      Functor.mapIso_hom]
    simp only [Category.assoc]
    rw [(Scheme.Modules.restrictFunctorIsoPullback a).hom.naturality_assoc]
    have hR' := congrArg (fun f => f ≫
      (Scheme.Modules.restrictFunctorIsoPullback a).hom.app ((F).restrict g) ≫
      (Scheme.Modules.pullback a).map e.hom ≫
      (Scheme.Modules.pullbackComp a b).hom.app Q) hR
    simpa only [R, D, lineRestrictionIsoAux, Iso.trans_hom, Iso.app_hom,
      Category.assoc] using hR'
  have hu := linePullbackSectionTop_refinement a g (V).ι C.embedding I hj hQ U
    (by rw [Scheme.Hom.comp_preimage]; exact hV.fromSpec_preimage_self.ge) (by rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self])
    ((originalIdealSectionsIso C.embedding U).inv x)
  have hsource : originalArithmeticConormalUnitTop C k x =
      (linePullbackIsoAux (V).ι C.embedding I).inv.app ⊤
        (pullbackSectionTop ((V).ι ≫ C.embedding) I U
          (by rw [Scheme.Hom.comp_preimage, Scheme.Opens.ι_preimage_self]) ((originalIdealSectionsIso C.embedding U).inv x)) :=
    originalConormalUnitTop_eq_composite (V).ι C.embedding I U _ _
  rw [he, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
    Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, hsource]
  rw [show D.hom.app ⊤ _ = _ from hu, pullbackSectionTop_map,
    originalConormalAffineSpec_unit]
  apply (show Function.Injective (((Scheme.Modules.pullbackComp a b).inv.app Q).app ⊤) from
    (ConcreteCategory.bijective_of_isIso _).1)
  simp only [← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id_app,
    Scheme.Modules.Hom.id_app, ConcreteCategory.id_apply]
  exact (pullbackSectionTop_comp a b Q ⊤ (by simp) (by simp) _).symm

end OriginalArithmeticAtlas
end ArithCoh.Faltings.RiemannRochConstruction
