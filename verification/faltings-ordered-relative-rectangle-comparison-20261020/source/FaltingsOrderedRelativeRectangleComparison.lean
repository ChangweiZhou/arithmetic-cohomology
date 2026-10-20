import RequestProject.Archimedean.OrderedFamily.ComplexOrderedQuotient
import RequestProject.Archimedean.H1BaseChange.AffineChartTensorModuleNaturality
import RequestProject.Archimedean.OriginalPullbackUnitNaturality

/-!
# Original ordered rectangles: coefficient tensors and both restriction maps

The exact source, dependency boundary, bounded compiler receipt, and complete
declaration-type/axiom audit are recorded together in the verification capsule.
The three imports reuse the existing checked affine and ordered-family sources.

The affine comparison used below is the existing arbitrary-ring-map comparison.
The new geometric ingredient is a constructed open immersion from its affine-base
pullback into the ORIGINAL total space. Its image, coefficient transport, scalar
map, and adjunction-unit section are fixed, not supplied as assumptions.

The ordered public endpoint uses the original line module and its local rank-one
frames. It applies to every r, including zero, and has no distinct-point condition.
Nothing here identifies a derived cone with an H0 map plus a constant H1 summand.
The actual chain-level evaluation and its overlap homotopies remain necessary.
-/

noncomputable section
set_option maxRecDepth 2000
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite NumberField
open scoped TensorProduct
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.ClosedImmersion

namespace ArithCoh.Archimedean.H1BaseChange.RelativeRectangle

/-! First isolate the canonical open-immersion transport. These helpers use
only pullback composition and the original restriction adjunction. -/

private def openPullbackSectionsIso {Z T X : Scheme}
    (k : Z ⟶ T) [IsOpenImmersion k] (p : T ⟶ X)
    (E : X.Modules) (U : X.Opens) :
    Γ((Scheme.Modules.pullback (k ≫ p)).obj E, (k ≫ p) ⁻¹ᵁ U) ≅
      Γ((Scheme.Modules.pullback p).obj E, k ''ᵁ ((k ≫ p) ⁻¹ᵁ U)) :=
  ((Scheme.Modules.toPresheaf Z).mapIso
      ((Scheme.Modules.pullbackComp k p).app E).symm).app (op ((k ≫ p) ⁻¹ᵁ U)) ≪≫
    ((Scheme.Modules.toPresheaf Z).mapIso
      ((Scheme.Modules.restrictFunctorIsoPullback k).app
        ((Scheme.Modules.pullback p).obj E)).symm).app (op ((k ≫ p) ⁻¹ᵁ U)) ≪≫
    Scheme.Modules.restrictAppIso k ((Scheme.Modules.pullback p).obj E)
      ((k ≫ p) ⁻¹ᵁ U)

private theorem openPullbackSectionsIso_smul {Z T X : Scheme}
    (k : Z ⟶ T) [IsOpenImmersion k] (p : T ⟶ X)
    (E : X.Modules) (U : X.Opens)
    (a : Γ(Z, (k ≫ p) ⁻¹ᵁ U))
    (s : Γ((Scheme.Modules.pullback (k ≫ p)).obj E, (k ≫ p) ⁻¹ᵁ U)) :
    (openPullbackSectionsIso k p E U).hom (a • s) =
      (k.appIso ((k ≫ p) ⁻¹ᵁ U)).inv a •
        (openPullbackSectionsIso k p E U).hom s := by
  change ((Scheme.Modules.restrictFunctorIsoPullback k).inv.app
      ((Scheme.Modules.pullback p).obj E)).app ((k ≫ p) ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackComp k p).inv.app E).app ((k ≫ p) ⁻¹ᵁ U) (a • s)) = _
  rw [Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul]
  rfl

private theorem openPullbackSectionsIso_unit {Z T X : Scheme}
    (k : Z ⟶ T) [IsOpenImmersion k] (p : T ⟶ X)
    (E : X.Modules) (U : X.Opens) (s : Γ(E, U)) :
    (openPullbackSectionsIso k p E U).hom
        (((Scheme.Modules.pullbackPushforwardAdjunction (k ≫ p)).unit.app E).app U s) =
      ((Scheme.Modules.pullback p).obj E).presheaf.map
        (homOfLE (k.image_preimage_le (p ⁻¹ᵁ U))).op
        (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app E).app U s) := by
  have hc := congrArg
    (fun z : E ⟶ (Scheme.Modules.pushforward (k ≫ p)).obj
        ((Scheme.Modules.pullback k).obj ((Scheme.Modules.pullback p).obj E)) =>
      z.app U s)
    (originalPullbackComp_unit k p E)
  have hc' :
      ((Scheme.Modules.pullbackComp k p).inv.app E).app ((k ≫ p) ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackPushforwardAdjunction (k ≫ p)).unit.app E).app U s) =
        ((Scheme.Modules.pullbackPushforwardAdjunction k).unit.app
          ((Scheme.Modules.pullback p).obj E)).app (p ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app E).app U s) := by
    exact hc
  change ((Scheme.Modules.restrictFunctorIsoPullback k).inv.app
      ((Scheme.Modules.pullback p).obj E)).app ((k ≫ p) ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackComp k p).inv.app E).app ((k ≫ p) ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackPushforwardAdjunction (k ≫ p)).unit.app E).app U s)) = _
  rw [hc']
  exact originalRestrictPullback_unit_section k ((Scheme.Modules.pullback p).obj E)
    (p ⁻¹ᵁ U) _

private def openPullbackSectionsIsoOfEq {Z T X : Scheme}
    (k : Z ⟶ T) [IsOpenImmersion k] (p : T ⟶ X) (q : Z ⟶ X)
    (h : k ≫ p = q) (E : X.Modules) (U : X.Opens) :
    Γ((Scheme.Modules.pullback q).obj E, q ⁻¹ᵁ U) ≅
      Γ((Scheme.Modules.pullback p).obj E, k ''ᵁ (q ⁻¹ᵁ U)) := by
  subst q
  exact openPullbackSectionsIso k p E U

private theorem openPullbackSectionsIsoOfEq_smul {Z T X : Scheme}
    (k : Z ⟶ T) [IsOpenImmersion k] (p : T ⟶ X) (q : Z ⟶ X)
    (h : k ≫ p = q) (E : X.Modules) (U : X.Opens)
    (a : Γ(Z, q ⁻¹ᵁ U)) (s : Γ((Scheme.Modules.pullback q).obj E, q ⁻¹ᵁ U)) :
    (openPullbackSectionsIsoOfEq k p q h E U).hom (a • s) =
      (k.appIso (q ⁻¹ᵁ U)).inv a •
        (openPullbackSectionsIsoOfEq k p q h E U).hom s := by
  subst q
  exact openPullbackSectionsIso_smul k p E U a s

private theorem openPullbackSectionsIsoOfEq_unit {Z T X : Scheme}
    (k : Z ⟶ T) [IsOpenImmersion k] (p : T ⟶ X) (q : Z ⟶ X)
    (h : k ≫ p = q) (E : X.Modules) (U : X.Opens) (s : Γ(E, U)) :
    (openPullbackSectionsIsoOfEq k p q h E U).hom
        (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app E).app U s) =
      ((Scheme.Modules.pullback p).obj E).presheaf.map
        (homOfLE (show k ''ᵁ (q ⁻¹ᵁ U) ≤ p ⁻¹ᵁ U by
          rw [← h, Scheme.Hom.comp_preimage]
          exact k.image_preimage_le _)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app E).app U s) := by
  subst q
  exact openPullbackSectionsIso_unit k p E U s

variable {R : Type} [CommRing R] {X Y : Scheme}
  (f : X ⟶ Spec (CommRingCat.of R)) (g : Y ⟶ Spec (CommRingCat.of R))

abbrev total : Scheme := pullback f g
abbrev first : total f g ⟶ X := pullback.fst f g
abbrev projection : total f g ⟶ Y := pullback.snd f g
abbrev coefficient (E : X.Modules) : (total f g).Modules :=
  (Scheme.Modules.pullback (first f g)).obj E

/-- The original rectangle in the original total space. -/
def rectangle (U : X.Opens) (V : Y.Opens) : (total f g).Opens :=
  first f g ⁻¹ᵁ U ⊓ projection f g ⁻¹ᵁ V

private abbrev baseOpen (V : Y.Opens) : (total f g).Opens := projection f g ⁻¹ᵁ V
private def baseMap (V : Y.Opens) : R →+* Γ(Y, V) := by
  letI := g.sectionsAlgebra V
  exact algebraMap R Γ(Y, V)
private abbrev chart (V : Y.Opens) : Scheme :=
  pullback f (Spec.map (CommRingCat.ofHom (baseMap g V)))
private abbrev chartFirst (V : Y.Opens) : chart f g V ⟶ X :=
  pullback.fst f (Spec.map (CommRingCat.ofHom (baseMap g V)))
private abbrev chartProjection (V : Y.Opens) : chart f g V ⟶ Spec Γ(Y, V) :=
  pullback.snd f (Spec.map (CommRingCat.ofHom (baseMap g V)))

/-- Restricting the ACTUAL base projection gives the actual pullback square. -/
private theorem baseOpen_isPullback (V : Y.Opens) :
    IsPullback ((baseOpen f g V).ι ≫ first f g) (projection f g ∣_ V)
      f (V.ι ≫ g) :=
  ((isPullback_morphismRestrict (projection f g) V).paste_vert
    (IsPullback.of_hasPullback f g).flip).flip

private theorem baseChart_isPullback (V : Y.Opens) (hV : IsAffineOpen V) :
    IsPullback ((baseOpen f g V).ι ≫ first f g)
      ((projection f g ∣_ V) ≫ hV.isoSpec.hom)
      f (Spec.map (CommRingCat.ofHom (baseMap g V))) := by
  refine (baseOpen_isPullback f g V).of_iso
    (Iso.refl _) (Iso.refl _) hV.isoSpec (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · simp
  · change (V.ι ≫ g) ≫ 𝟙 _ = hV.isoSpec.hom ≫
      Spec.map (CommRingCat.ofHom (baseMap g V))
    rw [show Spec.map (CommRingCat.ofHom (baseMap g V)) = hV.fromSpec ≫ g from
      sectionsAlgebra_spec g V hV]
    simp only [IsAffineOpen.fromSpec, Category.assoc, Iso.hom_inv_id_assoc,
      Category.comp_id]

private def baseChartIso (V : Y.Opens) (hV : IsAffineOpen V) :
    (baseOpen f g V).toScheme ≅ chart f g V :=
  (baseChart_isPullback f g V hV).isoPullback

/-- The affine-base model enters the original total space by a constructed
open immersion, not by a supplied base-change or coefficient comparison. -/
private def baseChartMap (V : Y.Opens) (hV : IsAffineOpen V) :
    chart f g V ⟶ total f g :=
  (baseChartIso f g V hV).inv ≫ (baseOpen f g V).ι

private instance baseChartMap_isOpenImmersion (V : Y.Opens) (hV : IsAffineOpen V) :
    IsOpenImmersion (baseChartMap f g V hV) := by
  dsimp [baseChartMap]
  infer_instance

@[reassoc] private theorem baseChartMap_first (V : Y.Opens) (hV : IsAffineOpen V) :
    baseChartMap f g V hV ≫ first f g = chartFirst f g V := by
  simpa only [baseChartMap, Category.assoc] using
    (baseChart_isPullback f g V hV).isoPullback_inv_fst

@[reassoc] private theorem baseChartMap_projection (V : Y.Opens) (hV : IsAffineOpen V) :
    baseChartMap f g V hV ≫ projection f g = chartProjection f g V ≫ hV.fromSpec := by
  have h := congrArg (fun z => z ≫ hV.isoSpec.inv ≫ V.ι)
    (baseChart_isPullback f g V hV).isoPullback_inv_snd
  simpa only [baseChartMap, baseChartIso, Category.assoc,
    Iso.hom_inv_id_assoc, morphismRestrict_ι, IsAffineOpen.fromSpec] using h

private theorem baseChartMap_image (U : X.Opens) (V : Y.Opens) (hV : IsAffineOpen V) :
    baseChartMap f g V hV ''ᵁ (chartFirst f g V ⁻¹ᵁ U) = rectangle f g U V := by
  rw [← baseChartMap_first f g V hV, Scheme.Hom.comp_preimage,
    Scheme.Hom.image_preimage_eq_opensRange_inf]
  simp only [baseChartMap, Scheme.Hom.opensRange_comp_of_isIso,
    Scheme.Opens.opensRange_ι, baseOpen, rectangle, inf_comm]

/-- The actual rectangle is affine. No acyclicity or module comparison is
assumed: the affine-base chart is carried through the constructed open immersion. -/
theorem rectangle_isAffineOpen (U : X.Opens) (hU : IsAffineOpen U)
    (V : Y.Opens) (hV : IsAffineOpen V) : IsAffineOpen (rectangle f g U V) := by
  have hChart : IsAffineOpen (chartFirst f g V ⁻¹ᵁ U) :=
    affineChart_isAffineOpen f (baseMap g V) U hU
  simpa only [baseChartMap_image] using
    hChart.image_of_isOpenImmersion (baseChartMap f g V hV)

/-- The section transport is a composite of canonical, proved isomorphisms. -/
private def chartSectionsIso (E : X.Modules) (U : X.Opens)
    (V : Y.Opens) (hV : IsAffineOpen V) :
    Γ((Scheme.Modules.pullback (chartFirst f g V)).obj E, chartFirst f g V ⁻¹ᵁ U) ≅
      Γ(coefficient f g E, rectangle f g U V) :=
  openPullbackSectionsIsoOfEq (baseChartMap f g V hV) (first f g) (chartFirst f g V)
      (baseChartMap_first f g V hV) E U ≪≫
    (coefficient f g E).presheaf.mapIso (eqToIso (baseChartMap_image f g U V hV).symm).op

/-- The transported unit is the restriction of the SAME global pullback-unit
section. In particular it is not chosen independently on each affine base. -/
private theorem chartSectionsIso_unit (E : X.Modules) (U : X.Opens)
    (V : Y.Opens) (hV : IsAffineOpen V) (s : Γ(E, U)) :
    (chartSectionsIso f g E U V hV).hom
        (((Scheme.Modules.pullbackPushforwardAdjunction (chartFirst f g V)).unit.app E).app U s) =
      (coefficient f g E).presheaf.map
        (homOfLE (show rectangle f g U V ≤ first f g ⁻¹ᵁ U from inf_le_left)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction (first f g)).unit.app E).app U s) := by
  change (coefficient f g E).presheaf.map
      (eqToHom (baseChartMap_image f g U V hV).symm).op
      ((openPullbackSectionsIsoOfEq (baseChartMap f g V hV) (first f g)
        (chartFirst f g V) (baseChartMap_first f g V hV) E U).hom _) = _
  rw [openPullbackSectionsIsoOfEq_unit, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

/-- The affine-model scalar map transports to the literal second-projection
map on the rectangle. This verifies the scalar action instead of supplying it. -/
private theorem chart_scalar_map (U : X.Opens) (V : Y.Opens) (hV : IsAffineOpen V) :
    (Scheme.ΓSpecIso Γ(Y, V)).inv ≫
        (chartProjection f g V).appLE ⊤ (chartFirst f g V ⁻¹ᵁ U) le_top ≫
        ((baseChartMap f g V hV).appIso (chartFirst f g V ⁻¹ᵁ U)).inv ≫
        (total f g).presheaf.map (eqToHom (baseChartMap_image f g U V hV).symm).op =
      (projection f g).appLE V (rectangle f g U V) inf_le_right := by
  have h :
      (projection f g).appLE V
          (baseChartMap f g V hV ''ᵁ (chartFirst f g V ⁻¹ᵁ U))
          (by rw [baseChartMap_image]; exact inf_le_right) ≫
          ((baseChartMap f g V hV).appIso (chartFirst f g V ⁻¹ᵁ U)).hom =
        (Scheme.ΓSpecIso Γ(Y, V)).inv ≫
          (chartProjection f g V).appLE ⊤ (chartFirst f g V ⁻¹ᵁ U) le_top := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
    simp only [baseChartMap_projection, Scheme.Hom.comp_appLE]
    rw [hV.fromSpec_app_self, Category.assoc, Scheme.Hom.map_appLE]
  rw [← Category.assoc, ← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact (projection f g).appLE_map _ _

private theorem chartSectionsIso_base_smul (E : X.Modules) (U : X.Opens)
    (V : Y.Opens) (hV : IsAffineOpen V) (a : Γ(Y, V))
    (s : Γ((Scheme.Modules.pullback (chartFirst f g V)).obj E, chartFirst f g V ⁻¹ᵁ U)) :
    letI := (chartProjection f g V).sectionsAlgebra (chartFirst f g V ⁻¹ᵁ U)
    letI : Module Γ(Y, V)
        Γ((Scheme.Modules.pullback (chartFirst f g V)).obj E, chartFirst f g V ⁻¹ᵁ U) :=
      Module.compHom _ (algebraMap Γ(Y, V) Γ(chart f g V, chartFirst f g V ⁻¹ᵁ U))
    (chartSectionsIso f g E U V hV).hom (a • s) =
      ((projection f g).appLE V (rectangle f g U V) inf_le_right a) •
        (chartSectionsIso f g E U V hV).hom s := by
  letI := (chartProjection f g V).sectionsAlgebra (chartFirst f g V ⁻¹ᵁ U)
  letI : Module Γ(Y, V)
      Γ((Scheme.Modules.pullback (chartFirst f g V)).obj E, chartFirst f g V ⁻¹ᵁ U) :=
    Module.compHom _ (algebraMap Γ(Y, V) Γ(chart f g V, chartFirst f g V ⁻¹ᵁ U))
  change (coefficient f g E).presheaf.map
      (eqToHom (baseChartMap_image f g U V hV).symm).op
      ((openPullbackSectionsIsoOfEq (baseChartMap f g V hV) (first f g)
        (chartFirst f g V) (baseChartMap_first f g V hV) E U).hom
          ((algebraMap Γ(Y, V) Γ(chart f g V, chartFirst f g V ⁻¹ᵁ U) a) • s)) = _
  rw [openPullbackSectionsIsoOfEq_smul, Scheme.Modules.map_smul]
  congr 1
  exact congrArg (fun z => z.hom a) (chart_scalar_map f g U V hV)

/-- The actual rectangle tensor comparison. No equivalence, coherence square,
or base-change theorem is an input: the only module hypothesis is affine
quasicoherence, eliminated for original line modules at the ordered endpoint. -/
def tensorModuleEquiv (E : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (V : Y.Opens) (hV : IsAffineOpen V) [(E.restrict hU.fromSpec).IsQuasicoherent] :
    letI := f.sectionsAlgebra U
    letI := g.sectionsAlgebra V
    letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
    letI : Module Γ(Y, V) Γ(coefficient f g E, rectangle f g U V) :=
      Module.compHom _ ((projection f g).appLE V (rectangle f g U V) inf_le_right).hom
    Γ(Y, V) ⊗[R] Γ(E, U) ≃ₗ[Γ(Y, V)] Γ(coefficient f g E, rectangle f g U V) := by
  letI := f.sectionsAlgebra U
  letI := g.sectionsAlgebra V
  letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
  letI : Module Γ(Y, V) Γ(coefficient f g E, rectangle f g U V) :=
    Module.compHom _ ((projection f g).appLE V (rectangle f g U V) inf_le_right).hom
  letI := (chartProjection f g V).sectionsAlgebra (chartFirst f g V ⁻¹ᵁ U)
  letI : Module Γ(Y, V)
      Γ((Scheme.Modules.pullback (chartFirst f g V)).obj E, chartFirst f g V ⁻¹ᵁ U) :=
    Module.compHom _ (algebraMap Γ(Y, V) Γ(chart f g V, chartFirst f g V ⁻¹ᵁ U))
  let e : Γ(Y, V) ⊗[R] Γ(E, U) ≃ₗ[Γ(Y, V)]
      Γ((Scheme.Modules.pullback (chartFirst f g V)).obj E, chartFirst f g V ⁻¹ᵁ U) :=
    affineChartTensorModuleEquiv f (baseMap g V) U hU E
  let d := chartSectionsIso f g E U V hV
  refine { e.toAddEquiv.trans d.addCommGroupIsoToAddEquiv with map_smul' := ?_ }
  intro a t
  change d.hom (e (a • t)) = a • d.hom (e t)
  rw [map_smul]
  exact chartSectionsIso_base_smul f g E U V hV a (e t)

/-- Pure tensors are the literal original unit section multiplied by the
literal projection scalar. This is the normalization used by both restrictions. -/
theorem tensorModuleEquiv_tmul (E : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (V : Y.Opens) (hV : IsAffineOpen V) [(E.restrict hU.fromSpec).IsQuasicoherent]
    (a : Γ(Y, V)) (s : Γ(E, U)) :
    letI := f.sectionsAlgebra U
    letI := g.sectionsAlgebra V
    letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
    letI : Module Γ(Y, V) Γ(coefficient f g E, rectangle f g U V) :=
      Module.compHom _ ((projection f g).appLE V (rectangle f g U V) inf_le_right).hom
    tensorModuleEquiv f g E U hU V hV (a ⊗ₜ[R] s) =
      ((projection f g).appLE V (rectangle f g U V) inf_le_right a) •
        (coefficient f g E).presheaf.map
        (homOfLE (show rectangle f g U V ≤ first f g ⁻¹ᵁ U from inf_le_left)).op
          (((Scheme.Modules.pullbackPushforwardAdjunction (first f g)).unit.app E).app U s) := by
  letI := f.sectionsAlgebra U
  letI := g.sectionsAlgebra V
  letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
  letI : Module Γ(Y, V) Γ(coefficient f g E, rectangle f g U V) :=
    Module.compHom _ ((projection f g).appLE V (rectangle f g U V) inf_le_right).hom
  change (chartSectionsIso f g E U V hV).hom
      (affineChartTensorModuleEquiv f (baseMap g V) U hU E (a ⊗ₜ[R] s)) = _
  rw [affineChartTensorModuleEquiv_tmul, chartSectionsIso_base_smul, chartSectionsIso_unit]

/-- Actual base-open restriction. This changes the coefficient ring through
its original restriction algebra map, not through a chosen base-change map. -/
theorem tensorModuleEquiv_restrict_base (E : X.Modules)
    (U : X.Opens) (hU : IsAffineOpen U) {V' V : Y.Opens} (h : V' ≤ V)
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V')
    [(E.restrict hU.fromSpec).IsQuasicoherent] :
    letI := f.sectionsAlgebra U
    letI := g.sectionsAlgebra V
    letI := g.sectionsAlgebra V'
    letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
    letI : Module Γ(Y, V) Γ(coefficient f g E, rectangle f g U V) :=
      Module.compHom _ ((projection f g).appLE V (rectangle f g U V) inf_le_right).hom
    letI : Module Γ(Y, V') Γ(coefficient f g E, rectangle f g U V') :=
      Module.compHom _ ((projection f g).appLE V' (rectangle f g U V') inf_le_right).hom
    ∀ t : Γ(Y, V) ⊗[R] Γ(E, U),
      (coefficient f g E).presheaf.map
          (homOfLE (inf_le_inf le_rfl ((projection f g).preimage_mono h))).op
          (tensorModuleEquiv f g E U hU V hV t) =
        tensorModuleEquiv f g E U hU V' hV'
          (TensorProduct.map (affineSectionRestrictionAlgHom g h).toLinearMap
            (LinearMap.id : Γ(E, U) →ₗ[R] Γ(E, U)) t) := by
  letI := f.sectionsAlgebra U
  letI := g.sectionsAlgebra V
  letI := g.sectionsAlgebra V'
  letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
  letI : Module Γ(Y, V) Γ(coefficient f g E, rectangle f g U V) :=
    Module.compHom _ ((projection f g).appLE V (rectangle f g U V) inf_le_right).hom
  letI : Module Γ(Y, V') Γ(coefficient f g E, rectangle f g U V') :=
    Module.compHom _ ((projection f g).appLE V' (rectangle f g U V') inf_le_right).hom
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a s =>
      rw [tensorModuleEquiv_tmul, Scheme.Modules.map_smul, TensorProduct.map_tmul,
        LinearMap.id_apply, tensorModuleEquiv_tmul]
      congr 1
      · have h₁ := (projection f g).appLE_map
          (U := V) (V := rectangle f g U V) inf_le_right
          (homOfLE (inf_le_inf le_rfl ((projection f g).preimage_mono h))).op
        have h₂ := (projection f g).map_appLE
          (U := V') (V := rectangle f g U V') inf_le_right (homOfLE h).op
        exact congrArg (fun z => z.hom a) (h₁.trans h₂.symm)
      · erw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl

/-- Actual curve-open restriction, with the base-open ring left fixed. -/
theorem tensorModuleEquiv_restrict_curve (E : X.Modules)
    {U' U : X.Opens} (h : U' ≤ U) (hU : IsAffineOpen U) (hU' : IsAffineOpen U')
    (V : Y.Opens) (hV : IsAffineOpen V)
    [(E.restrict hU.fromSpec).IsQuasicoherent]
    [(E.restrict hU'.fromSpec).IsQuasicoherent] :
    letI := f.sectionsAlgebra U
    letI := f.sectionsAlgebra U'
    letI := g.sectionsAlgebra V
    letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
    letI : Module R Γ(E, U') := Module.compHom _ (algebraMap R Γ(X, U'))
    letI : Module Γ(Y, V) Γ(coefficient f g E, rectangle f g U V) :=
      Module.compHom _ ((projection f g).appLE V (rectangle f g U V) inf_le_right).hom
    letI : Module Γ(Y, V) Γ(coefficient f g E, rectangle f g U' V) :=
      Module.compHom _ ((projection f g).appLE V (rectangle f g U' V) inf_le_right).hom
    ∀ t : Γ(Y, V) ⊗[R] Γ(E, U),
      (coefficient f g E).presheaf.map
          (homOfLE (inf_le_inf ((first f g).preimage_mono h) le_rfl)).op
          (tensorModuleEquiv f g E U hU V hV t) =
        tensorModuleEquiv f g E U' hU' V hV
          ((baseLinearSectionRestriction f E h).lTensor Γ(Y, V) t) := by
  letI := f.sectionsAlgebra U
  letI := f.sectionsAlgebra U'
  letI := g.sectionsAlgebra V
  letI : Module R Γ(E, U) := Module.compHom _ (algebraMap R Γ(X, U))
  letI : Module R Γ(E, U') := Module.compHom _ (algebraMap R Γ(X, U'))
  letI : Module Γ(Y, V) Γ(coefficient f g E, rectangle f g U V) :=
    Module.compHom _ ((projection f g).appLE V (rectangle f g U V) inf_le_right).hom
  letI : Module Γ(Y, V) Γ(coefficient f g E, rectangle f g U' V) :=
    Module.compHom _ ((projection f g).appLE V (rectangle f g U' V) inf_le_right).hom
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a s =>
      rw [tensorModuleEquiv_tmul, Scheme.Modules.map_smul, LinearMap.lTensor_tmul,
        tensorModuleEquiv_tmul]
      congr 1
      · exact congrArg (fun z => z.hom a)
          ((projection f g).appLE_map (U := V) (V := rectangle f g U V) inf_le_right
            (homOfLE (inf_le_inf ((first f g).preimage_mono h) le_rfl)).op)
      · rw [baseLinearSectionRestriction_apply]
        have hn := congrArg
          (fun z : Γ(E, U) ⟶ Γ(coefficient f g E, first f g ⁻¹ᵁ U') => z s)
          (((Scheme.Modules.pullbackPushforwardAdjunction (first f g)).unit.app E).mapPresheaf.naturality
            (homOfLE h).op)
        change (coefficient f g E).presheaf.map _
            ((coefficient f g E).presheaf.map _ _) =
          (coefficient f g E).presheaf.map _
            (((Scheme.Modules.pullbackPushforwardAdjunction (first f g)).unit.app E).app U'
              (E.presheaf.map (homOfLE h).op s))
        rw [show ((Scheme.Modules.pullbackPushforwardAdjunction (first f g)).unit.app E).app U'
            (E.presheaf.map (homOfLE h).op s) =
          (coefficient f g E).presheaf.map
            (homOfLE ((first f g).preimage_mono h)).op
            (((Scheme.Modules.pullbackPushforwardAdjunction (first f g)).unit.app E).app U s)
          from hn]
        have hr :
            (coefficient f g E).presheaf.map
                (homOfLE (show rectangle f g U V ≤ first f g ⁻¹ᵁ U from inf_le_left)).op ≫
              (coefficient f g E).presheaf.map
                (homOfLE (inf_le_inf ((first f g).preimage_mono h) le_rfl)).op =
            (coefficient f g E).presheaf.map
                (homOfLE ((first f g).preimage_mono h)).op ≫
              (coefficient f g E).presheaf.map
                (homOfLE (show rectangle f g U' V ≤ first f g ⁻¹ᵁ U' from inf_le_left)).op := by
          rw [← Functor.map_comp, ← Functor.map_comp]
          rfl
        exact congrArg
          (fun z : Γ(coefficient f g E, first f g ⁻¹ᵁ U) ⟶
              Γ(coefficient f g E, rectangle f g U' V) =>
            z (((Scheme.Modules.pullbackPushforwardAdjunction (first f g)).unit.app E).app U s)) hr

end ArithCoh.Archimedean.H1BaseChange.RelativeRectangle

namespace ArithCoh.Archimedean.OrderedFamily

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

/-- Rectangle in the genuine ordered total space, with no deleted collision locus. -/
abbrev orderedRectangle (r : ℕ) (U : (complexFibre C σ).Opens)
    (V : (orderedParameters C σ r).left.Opens) : (orderedTotal C σ r).Opens :=
  H1BaseChange.RelativeRectangle.rectangle (complexFibreMap C σ)
    (orderedParameters C σ r).hom U V

/-- Actual affine rectangles in the full ordered total space, including the
zero-rank family and collision loci. -/
theorem orderedRectangle_isAffineOpen (r : ℕ)
    (U : (complexFibre C σ).Opens) (hU : IsAffineOpen U)
    (V : (orderedParameters C σ r).left.Opens) (hV : IsAffineOpen V) :
    IsAffineOpen (orderedRectangle C σ r U V) :=
  H1BaseChange.RelativeRectangle.rectangle_isAffineOpen (complexFibreMap C σ)
    (orderedParameters C σ r).hom U hU V hV

/-- Quasicoherence needed by the accepted affine comparison is derived from
the original rank-one frames through the original affine restriction. -/
private theorem orderedRectangle_affineQuasicoherent
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
    (U : (complexFibre C σ).Opens) (hU : IsAffineOpen U) :
    (E.restrict hU.fromSpec).IsQuasicoherent := by
  haveI : ((Scheme.Modules.pullback hU.fromSpec).obj E).IsQuasicoherent :=
    isQuasicoherent_of_localRankOneFrames _ (pullback_locallyRankOne hU.fromSpec E hE)
  exact (SheafOfModules.isQuasicoherent (Spec Γ(complexFibre C σ, U)).ringCatSheaf).prop_of_iso ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).app E).symm
      inferInstance

/-- The requested ordered-line rectangle equivalence with its original
projection-ring action and no extra quasicoherence premise. -/
def orderedRectangleTensorModuleEquiv (r : ℕ)
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
    (U : (complexFibre C σ).Opens) (hU : IsAffineOpen U)
    (V : (orderedParameters C σ r).left.Opens) (hV : IsAffineOpen V) :
    letI : Algebra ℂ Γ(complexFibre C σ, U) := (complexFibreMap C σ).sectionsAlgebra U
    letI : Algebra ℂ Γ((orderedParameters C σ r).left, V) :=
      (orderedParameters C σ r).hom.sectionsAlgebra V
    letI : Module ℂ Γ(E, U) := Module.compHom _ (algebraMap ℂ Γ(complexFibre C σ, U))
    letI : Module Γ((orderedParameters C σ r).left, V)
        Γ(orderedCoefficient C σ r E, orderedRectangle C σ r U V) :=
      Module.compHom _ ((orderedProjection C σ r).appLE V
        (orderedRectangle C σ r U V) inf_le_right).hom
    Γ((orderedParameters C σ r).left, V) ⊗[ℂ] Γ(E, U) ≃ₗ[Γ((orderedParameters C σ r).left, V)]
      Γ(orderedCoefficient C σ r E, orderedRectangle C σ r U V) := by
  haveI := orderedRectangle_affineQuasicoherent C σ E hE U hU
  exact H1BaseChange.RelativeRectangle.tensorModuleEquiv (complexFibreMap C σ)
    (orderedParameters C σ r).hom E U hU V hV

/-- Public normalization to the SAME original global pullback-unit section. -/
theorem orderedRectangleTensorModuleEquiv_tmul (r : ℕ)
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
    (U : (complexFibre C σ).Opens) (hU : IsAffineOpen U)
    (V : (orderedParameters C σ r).left.Opens) (hV : IsAffineOpen V)
    (a : Γ((orderedParameters C σ r).left, V)) (s : Γ(E, U)) :
    letI : Algebra ℂ Γ(complexFibre C σ, U) := (complexFibreMap C σ).sectionsAlgebra U
    letI : Algebra ℂ Γ((orderedParameters C σ r).left, V) :=
      (orderedParameters C σ r).hom.sectionsAlgebra V
    letI : Module ℂ Γ(E, U) := Module.compHom _ (algebraMap ℂ Γ(complexFibre C σ, U))
    letI : Module Γ((orderedParameters C σ r).left, V)
        Γ(orderedCoefficient C σ r E, orderedRectangle C σ r U V) :=
      Module.compHom _ ((orderedProjection C σ r).appLE V
        (orderedRectangle C σ r U V) inf_le_right).hom
    orderedRectangleTensorModuleEquiv C σ r E hE U hU V hV (a ⊗ₜ[ℂ] s) =
      ((orderedProjection C σ r).appLE V (orderedRectangle C σ r U V) inf_le_right a) •
        (orderedCoefficient C σ r E).presheaf.map
          (homOfLE (show orderedRectangle C σ r U V ≤
            pullback.fst (complexFibreMap C σ) (orderedParameters C σ r).hom ⁻¹ᵁ U from inf_le_left)).op
          (((Scheme.Modules.pullbackPushforwardAdjunction
            (pullback.fst (complexFibreMap C σ) (orderedParameters C σ r).hom)).unit.app E).app U s) := by
  haveI := orderedRectangle_affineQuasicoherent C σ E hE U hU
  exact H1BaseChange.RelativeRectangle.tensorModuleEquiv_tmul (complexFibreMap C σ)
    (orderedParameters C σ r).hom E U hU V hV a s

/-- Restriction along an actual inclusion of affine base opens. The tensor
factor changes by the original algebra restriction Γ(V) → Γ(V'). -/
theorem orderedRectangleTensorModuleEquiv_restrict_base (r : ℕ)
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
    (U : (complexFibre C σ).Opens) (hU : IsAffineOpen U)
    {V' V : (orderedParameters C σ r).left.Opens} (h : V' ≤ V)
    (hV : IsAffineOpen V) (hV' : IsAffineOpen V') :
    letI : Algebra ℂ Γ(complexFibre C σ, U) := (complexFibreMap C σ).sectionsAlgebra U
    letI : Algebra ℂ Γ((orderedParameters C σ r).left, V) :=
      (orderedParameters C σ r).hom.sectionsAlgebra V
    letI : Algebra ℂ Γ((orderedParameters C σ r).left, V') :=
      (orderedParameters C σ r).hom.sectionsAlgebra V'
    letI : Module ℂ Γ(E, U) := Module.compHom _ (algebraMap ℂ Γ(complexFibre C σ, U))
    letI : Module Γ((orderedParameters C σ r).left, V)
        Γ(orderedCoefficient C σ r E, orderedRectangle C σ r U V) :=
      Module.compHom _ ((orderedProjection C σ r).appLE V
        (orderedRectangle C σ r U V) inf_le_right).hom
    letI : Module Γ((orderedParameters C σ r).left, V')
        Γ(orderedCoefficient C σ r E, orderedRectangle C σ r U V') :=
      Module.compHom _ ((orderedProjection C σ r).appLE V'
        (orderedRectangle C σ r U V') inf_le_right).hom
    ∀ t : Γ((orderedParameters C σ r).left, V) ⊗[ℂ] Γ(E, U),
      (orderedCoefficient C σ r E).presheaf.map
          (homOfLE (inf_le_inf le_rfl ((orderedProjection C σ r).preimage_mono h))).op
          (orderedRectangleTensorModuleEquiv C σ r E hE U hU V hV t) =
        orderedRectangleTensorModuleEquiv C σ r E hE U hU V' hV'
          (TensorProduct.map
            (H1BaseChange.affineSectionRestrictionAlgHom
              (R := ℂ) (X := (orderedParameters C σ r).left)
              (orderedParameters C σ r).hom h).toLinearMap
            (LinearMap.id : Γ(E, U) →ₗ[ℂ] Γ(E, U)) t) := by
  haveI := orderedRectangle_affineQuasicoherent C σ E hE U hU
  exact H1BaseChange.RelativeRectangle.tensorModuleEquiv_restrict_base (complexFibreMap C σ)
    (orderedParameters C σ r).hom E U hU h hV hV'

/-- Restriction along an actual inclusion of affine curve opens. -/
theorem orderedRectangleTensorModuleEquiv_restrict_curve (r : ℕ)
    (E : (complexFibre C σ).Modules) (hE : LocallyRankOne E)
    {U' U : (complexFibre C σ).Opens} (h : U' ≤ U)
    (hU : IsAffineOpen U) (hU' : IsAffineOpen U')
    (V : (orderedParameters C σ r).left.Opens) (hV : IsAffineOpen V) :
    letI : Algebra ℂ Γ(complexFibre C σ, U) := (complexFibreMap C σ).sectionsAlgebra U
    letI : Algebra ℂ Γ(complexFibre C σ, U') := (complexFibreMap C σ).sectionsAlgebra U'
    letI : Algebra ℂ Γ((orderedParameters C σ r).left, V) :=
      (orderedParameters C σ r).hom.sectionsAlgebra V
    letI : Module ℂ Γ(E, U) := Module.compHom _ (algebraMap ℂ Γ(complexFibre C σ, U))
    letI : Module ℂ Γ(E, U') := Module.compHom _ (algebraMap ℂ Γ(complexFibre C σ, U'))
    letI : Module Γ((orderedParameters C σ r).left, V)
        Γ(orderedCoefficient C σ r E, orderedRectangle C σ r U V) :=
      Module.compHom _ ((orderedProjection C σ r).appLE V
        (orderedRectangle C σ r U V) inf_le_right).hom
    letI : Module Γ((orderedParameters C σ r).left, V)
        Γ(orderedCoefficient C σ r E, orderedRectangle C σ r U' V) :=
      Module.compHom _ ((orderedProjection C σ r).appLE V
        (orderedRectangle C σ r U' V) inf_le_right).hom
    ∀ t : Γ((orderedParameters C σ r).left, V) ⊗[ℂ] Γ(E, U),
      (orderedCoefficient C σ r E).presheaf.map
          (homOfLE (inf_le_inf
            ((pullback.fst (complexFibreMap C σ) (orderedParameters C σ r).hom).preimage_mono h)
            le_rfl)).op (orderedRectangleTensorModuleEquiv C σ r E hE U hU V hV t) =
        orderedRectangleTensorModuleEquiv C σ r E hE U' hU' V hV
          ((H1BaseChange.baseLinearSectionRestriction (complexFibreMap C σ) E h).lTensor Γ((orderedParameters C σ r).left, V) t) := by
  haveI := orderedRectangle_affineQuasicoherent C σ E hE U hU
  haveI := orderedRectangle_affineQuasicoherent C σ E hE U' hU'
  exact H1BaseChange.RelativeRectangle.tensorModuleEquiv_restrict_curve (complexFibreMap C σ)
    (orderedParameters C σ r).hom E h hU hU' V hV

end ArithCoh.Archimedean.OrderedFamily
