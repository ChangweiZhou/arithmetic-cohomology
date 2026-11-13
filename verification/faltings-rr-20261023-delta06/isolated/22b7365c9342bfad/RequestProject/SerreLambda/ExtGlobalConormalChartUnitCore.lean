module

public import RequestProject.RelativeCanonical.GlobalConormalCharts
public import RequestProject.SerreLambda.ExtGlobalConormalCoordinates
public import RequestProject.SerreLambda.ExtSourceConormalGenerators

/-! The original global conormal chart comparison on its actual class sections.
All geometric unit calculations are made over abstract schemes before the
single specialization to the existing affine chart isomorphism. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical

/-- The original six-factor chart comparison preserves the actual unit at an
arbitrary ambient open. The two equality transports record its affine-chart
evaluation at top, before replacing them by affine section coordinates. -/
theorem pullbackUnit_chartIso_top
    {S T X Y : Scheme.{0}}
    (i : X ⟶ Y) (g : S ⟶ X) (p : S ⟶ T) (q : T ⟶ Y)
    [IsOpenImmersion g] [IsOpenImmersion q]
    (h : g ≫ i = p ≫ q)
    (M : Y.Modules) (N : T.Modules) (P : S.Modules)
    (e : M.restrict q ≅ N)
    (a : (Scheme.Modules.pullback p).obj N ≅ P)
    (U : Y.Opens)
    (hg : g ⁻¹ᵁ (i ⁻¹ᵁ U) = ⊤)
    (hq : q ⁻¹ᵁ U = ⊤) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app U ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app
        ((Scheme.Modules.pullback i).obj M)).app (i ⁻¹ᵁ U) ≫
      ((Scheme.Modules.pullback g).obj
        ((Scheme.Modules.pullback i).obj M)).presheaf.map
          (eqToHom hg.symm).op ≫
      ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app
        ((Scheme.Modules.pullback i).obj M)).app ⊤ ≫
      ((Scheme.Modules.restrictFunctorIsoPullback g).app
          ((Scheme.Modules.pullback i).obj M) ≪≫
        (Scheme.Modules.pullbackComp g i).app M ≪≫
        (Scheme.Modules.pullbackCongr h).app M ≪≫
        (Scheme.Modules.pullbackComp p q).symm.app M ≪≫
        (Scheme.Modules.pullback p).mapIso
          ((Scheme.Modules.restrictFunctorIsoPullback q).symm.app M ≪≫ e) ≪≫
        a).hom.app ⊤ =
    ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M).app U ≫
      ((Scheme.Modules.pullback q).obj M).presheaf.map
        (eqToHom hq.symm).op ≫
      ((Scheme.Modules.restrictFunctorIsoPullback q).inv.app M).app ⊤ ≫
      e.hom.app ⊤ ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤ ≫
      a.hom.app ⊤ := by
  let F : X.Modules := (Scheme.Modules.pullback i).obj M
  let G : S.Modules := (Scheme.Modules.pullback g).obj F
  let H : S.Modules := (Scheme.Modules.pullback (g ≫ i)).obj M
  let J : S.Modules := (Scheme.Modules.pullback (p ≫ q)).obj M
  let Q : T.Modules := (Scheme.Modules.pullback q).obj M
  let R : S.Modules := (Scheme.Modules.pullback p).obj Q
  let L : S.Modules := (Scheme.Modules.pullback p).obj N
  let c : G ⟶ H := (Scheme.Modules.pullbackComp g i).hom.app M
  let d : H ⟶ J := (Scheme.Modules.pullbackCongr h).hom.app M
  let b : J ⟶ R := (Scheme.Modules.pullbackComp p q).inv.app M
  let β : Q ⟶ N := (Scheme.Modules.restrictFunctorIsoPullback q).inv.app M ≫ e.hom
  let ui := ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app U
  let ug := ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app (i ⁻¹ᵁ U)
  let ugi := ((Scheme.Modules.pullbackPushforwardAdjunction (g ≫ i)).unit.app M).app U
  let upq := ((Scheme.Modules.pullbackPushforwardAdjunction (p ≫ q)).unit.app M).app U
  let uq := ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M).app U
  let upQ : Q ⟶ (Scheme.Modules.pushforward p).obj R :=
    (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app Q
  let upN : N ⟶ (Scheme.Modules.pushforward p).obj L :=
    (Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N
  have hgi : (g ≫ i) ⁻¹ᵁ U = ⊤ := by
    simpa only [Scheme.Hom.comp_preimage] using hg
  have hpq : (p ≫ q) ⁻¹ᵁ U = ⊤ := by
    simp only [Scheme.Hom.comp_preimage, hq, Scheme.Hom.preimage_top]
  let tG := G.presheaf.map (eqToHom hg.symm).op
  let tH := H.presheaf.map (eqToHom hgi.symm).op
  let tJ := J.presheaf.map (eqToHom hpq.symm).op
  let tR := R.presheaf.map (eqToHom hpq.symm).op
  let tQ := Q.presheaf.map (eqToHom hq.symm).op
  have hc : tG ≫ c.app ⊤ = c.app ((g ≫ i) ⁻¹ᵁ U) ≫ tH :=
    c.mapPresheaf.naturality (eqToHom hgi.symm).op
  have hu₁ : ui ≫ ug ≫ tG ≫ c.app ⊤ = ugi ≫ tH := by
    calc
      _ = (ui ≫ ug ≫ c.app ((g ≫ i) ⁻¹ᵁ U)) ≫ tH := by
        rw [hc]
        simp only [Category.assoc]
      _ = _ := by
        simpa only [Category.assoc] using congrArg
          (fun k : M.presheaf.obj (op U) ⟶ H.presheaf.obj (op ((g ≫ i) ⁻¹ᵁ U)) =>
            k ≫ tH) (pullbackUnit_comp_app g i M U)
  have hd : tH ≫ d.app ⊤ =
      d.app ((g ≫ i) ⁻¹ᵁ U) ≫ J.presheaf.map (eqToHom hgi.symm).op :=
    d.mapPresheaf.naturality (eqToHom hgi.symm).op
  have ht : J.presheaf.map (eqToHom hgi.symm).op =
      ((Scheme.Modules.pushforwardCongr h).hom.app J).app U ≫ tJ := by
    rw [Scheme.Modules.pushforwardCongr_hom_app_app]
    change J.presheaf.map _ = J.presheaf.map _ ≫ J.presheaf.map _
    rw [← J.presheaf.map_comp]
    exact congrArg J.presheaf.map (Subsingleton.elim _ _)
  have hcongr := congrArg
    (fun k : M ⟶ (Scheme.Modules.pushforward (p ≫ q)).obj J => k.app U)
    (pullbackUnit_congr h M)
  simp only [Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app] at hcongr
  have hu₂ : ugi ≫ tH ≫ d.app ⊤ = upq ≫ tJ := by
    calc
      _ = (ugi ≫ d.app ((g ≫ i) ⁻¹ᵁ U) ≫
          ((Scheme.Modules.pushforwardCongr h).hom.app J).app U) ≫ tJ := by
        rw [hd, ht]
        simp only [Category.assoc]
      _ = _ := by
        simpa only [Category.assoc] using congrArg
          (fun k : M.presheaf.obj (op U) ⟶ J.presheaf.obj (op ((p ≫ q) ⁻¹ᵁ U)) =>
            k ≫ tJ) hcongr
  have hb : tJ ≫ b.app ⊤ = b.app ((p ≫ q) ⁻¹ᵁ U) ≫ tR :=
    b.mapPresheaf.naturality (eqToHom hpq.symm).op
  have hη := upQ.mapPresheaf.naturality (eqToHom hq.symm).op
  simp only [Scheme.Modules.mapPresheaf_app,
    Scheme.Modules.pushforward_obj_presheaf_map] at hη
  have hpre : ((Opens.map p.base).map (eqToHom hq.symm)).op =
      (eqToHom hpq.symm).op := Subsingleton.elim _ _
  rw [hpre] at hη
  change tQ ≫ upQ.app ⊤ = upQ.app (q ⁻¹ᵁ U) ≫ tR at hη
  have hu₃ : upq ≫ tJ ≫ b.app ⊤ = uq ≫ tQ ≫ upQ.app ⊤ := by
    calc
      _ = (upq ≫ b.app ((p ≫ q) ⁻¹ᵁ U)) ≫ tR := by
        rw [hb]
        simp only [Category.assoc]
      _ = (uq ≫ upQ.app (q ⁻¹ᵁ U)) ≫ tR := by
        simpa only [Category.assoc] using congrArg
          (fun k : M.presheaf.obj (op U) ⟶ R.presheaf.obj (op ((p ≫ q) ⁻¹ᵁ U)) =>
            k ≫ tR) (pullbackUnit_comp_inv_app p q M U).symm
      _ = _ := by
        rw [Category.assoc, ← hη]
  have hβ := congrArg
    (fun k : Q ⟶ (Scheme.Modules.pushforward p).obj L => k.app ⊤)
    ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.naturality β)
  simp only [Scheme.Modules.Hom.comp_app, Functor.comp_map, Functor.id_map,
    Scheme.Modules.pushforward_map_app, Scheme.Hom.preimage_top] at hβ
  change β.app ⊤ ≫ upN.app ⊤ =
    upQ.app ⊤ ≫ ((Scheme.Modules.pullback p).map β).app ⊤ at hβ
  have hcancel (k : G.presheaf.obj (op ⊤) ⟶ P.presheaf.obj (op ⊤)) :
      ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app F).app ⊤ ≫
        ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app F).app ⊤ ≫ k = k := by
    rw [← Category.assoc, ← Scheme.Modules.Hom.comp_app,
      Iso.inv_hom_id_app, Scheme.Modules.Hom.id_app, Category.id_comp]
  simp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Functor.mapIso_hom,
    Scheme.Modules.Hom.comp_app]
  change ui ≫ ug ≫ tG ≫
      ((Scheme.Modules.restrictFunctorIsoPullback g).inv.app F).app ⊤ ≫
      ((Scheme.Modules.restrictFunctorIsoPullback g).hom.app F).app ⊤ ≫
      c.app ⊤ ≫ d.app ⊤ ≫ b.app ⊤ ≫
      ((Scheme.Modules.pullback p).map β).app ⊤ ≫ a.hom.app ⊤ =
    uq ≫ tQ ≫ ((Scheme.Modules.restrictFunctorIsoPullback q).inv.app M).app ⊤ ≫
      e.hom.app ⊤ ≫ upN.app ⊤ ≫ a.hom.app ⊤
  rw [hcancel]
  calc
    _ = (ui ≫ ug ≫ tG ≫ c.app ⊤) ≫ d.app ⊤ ≫ b.app ⊤ ≫
        ((Scheme.Modules.pullback p).map β).app ⊤ ≫ a.hom.app ⊤ := by
      simp only [Category.assoc]
    _ = (ugi ≫ tH ≫ d.app ⊤) ≫ b.app ⊤ ≫
        ((Scheme.Modules.pullback p).map β).app ⊤ ≫ a.hom.app ⊤ := by
      rw [hu₁]
      simp only [Category.assoc]
    _ = (upq ≫ tJ ≫ b.app ⊤) ≫
        ((Scheme.Modules.pullback p).map β).app ⊤ ≫ a.hom.app ⊤ := by
      rw [hu₂]
      simp only [Category.assoc]
    _ = (uq ≫ tQ ≫ upQ.app ⊤) ≫
        ((Scheme.Modules.pullback p).map β).app ⊤ ≫ a.hom.app ⊤ := by rw [hu₃]
    _ = _ := by
      simpa only [β, Scheme.Modules.Hom.comp_app, Category.assoc] using congrArg
        (fun k : Q.presheaf.obj (op ⊤) ⟶ L.presheaf.obj (op ⊤) =>
          uq ≫ tQ ≫ k ≫ a.hom.app ⊤) hβ.symm

/-- The original affine section coordinate is the actual transported unit
followed by the inverse restriction/pullback comparison. -/
@[reassoc]
theorem affinePullbackUnit_originalSections_inv
    {Y : Scheme.{0}} (M : Y.Modules) (U : Y.Opens) (hU : IsAffineOpen U) :
    ((Scheme.Modules.pullbackPushforwardAdjunction hU.fromSpec).unit.app M).app U ≫
      ((Scheme.Modules.pullback hU.fromSpec).obj M).presheaf.map
        (eqToHom hU.fromSpec_preimage_self.symm).op ≫
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app M).app ⊤ =
    (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map
      (affineSpecSectionsIso M U hU).inv := by
  rw [← Category.assoc, affinePullbackUnit_originalSections, Category.assoc,
    ← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id_app,
    Scheme.Modules.Hom.id_app]
  erw [Category.comp_id]

/-- The same original six-factor chain, now expressed in the actual affine
section coordinates while all sheaves and the lower chart map are abstract. -/
theorem affineChartIso_unit {X Y : Scheme.{0}} (i : X ⟶ Y)
    (U : Y.Opens) (hU : IsAffineOpen U) (hV : IsAffineOpen (i ⁻¹ᵁ U))
    (p : Spec Γ(X, i ⁻¹ᵁ U) ⟶ Spec Γ(Y, U))
    (h : hV.fromSpec ≫ i = p ≫ hU.fromSpec)
    (M : Y.Modules) (N : (Spec Γ(Y, U)).Modules)
    (P : (Spec Γ(X, i ⁻¹ᵁ U)).Modules)
    (e : M.restrict hU.fromSpec ≅ N)
    (a : (Scheme.Modules.pullback p).obj N ≅ P) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app M).app U ≫
      (forget₂ (ModuleCat Γ(X, i ⁻¹ᵁ U)) AddCommGrpCat).map
        (affineSpecSectionsIso ((Scheme.Modules.pullback i).obj M) (i ⁻¹ᵁ U) hV).inv ≫
      ((Scheme.Modules.restrictFunctorIsoPullback hV.fromSpec).app
          ((Scheme.Modules.pullback i).obj M) ≪≫
        (Scheme.Modules.pullbackComp hV.fromSpec i).app M ≪≫
        (Scheme.Modules.pullbackCongr h).app M ≪≫
        (Scheme.Modules.pullbackComp p hU.fromSpec).symm.app M ≪≫
        (Scheme.Modules.pullback p).mapIso
          ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).symm.app M ≪≫ e) ≪≫
        a).hom.app ⊤ =
    (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map
        (affineSpecSectionsIso M U hU).inv ≫
      e.hom.app ⊤ ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤ ≫
      a.hom.app ⊤ := by
  have hc := pullbackUnit_chartIso_top
    (S := Spec Γ(X, i ⁻¹ᵁ U)) (T := Spec Γ(Y, U)) (X := X) (Y := Y)
    i hV.fromSpec p hU.fromSpec h M N P e a U
    hV.fromSpec_preimage_self hU.fromSpec_preimage_self
  rw [affinePullbackUnit_originalSections_inv_assoc
      ((Scheme.Modules.pullback i).obj M) (i ⁻¹ᵁ U) hV,
    affinePullbackUnit_originalSections_inv_assoc M U hU] at hc
  exact hc

variable {X Y : Scheme.{0}} (i : X ⟶ Y) [IsClosedImmersion i]
  [(immersionIdealSheaf i).IsQuasicoherent]

/-- The actual existing global chart, in the original source and ambient
affine section coordinates. No compatibility of the chart is assumed. -/
theorem conormalAffineSpecIso_unit (U : Y.Opens) (hU : IsAffineOpen U) :
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
      (immersionIdealSheaf i)).app U ≫
      (forget₂ (ModuleCat Γ(X, i ⁻¹ᵁ U)) AddCommGrpCat).map
        (affineSpecSectionsIso (immersionConormalSheaf i) (i ⁻¹ᵁ U)
          (hU.preimage i)).inv ≫
      (conormalAffineSpecIso i U hU).hom.app ⊤ =
    (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map
        (affineSpecSectionsIso (immersionIdealSheaf i) U hU).inv ≫
      (idealAffineTildeIso i U hU).hom.app ⊤ ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map (i.app U))).unit.app
        (tilde (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)))).app ⊤ ≫
      (affineSourceConormalIso (i.app U) (i.app_surjective U hU)).hom.app ⊤ := by
  have hsquare : (hU.preimage i).fromSpec ≫ i = Spec.map (i.app U) ≫ hU.fromSpec := by
    simpa only [Scheme.Hom.appLE_eq_app] using
      (IsAffineOpen.SpecMap_appLE_fromSpec i hU (hU.preimage i) le_rfl).symm
  exact affineChartIso_unit (X := X) (Y := Y)
    i U hU (hU.preimage i) (Spec.map (i.app U)) hsquare
    (immersionIdealSheaf i)
    (tilde (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)))
    ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom
        (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).obj
      (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
        (RingHom.ker (i.app U).hom).Cotangent)))
    (idealAffineTildeIso i U hU)
    (affineSourceConormalIso (i.app U) (i.app_surjective U hU))

/-- The inverse-unit formula determines a tilde comparison on each actual
section coordinate. The elementary cancellation remains over abstract modules. -/
theorem affineTildeIso_generator_of_unit {B : CommRingCat.{0}}
    (M : (Spec B).Modules) (K : ModuleCat B)
    (e : M ≅ tilde K)
    (s : (moduleSpecΓFunctor (R := B)).obj M ≅ K)
    (h : (tilde.adjunction (R := B)).unit.app K ≫
      (moduleSpecΓFunctor (R := B)).map e.inv = s.inv)
    (x : K) :
    e.hom.app ⊤ (s.inv x) = (tilde.isoTop (R := B) K).hom x := by
  have hx := ConcreteCategory.congr_hom h x
  change e.inv.app ⊤ ((tilde.isoTop (R := B) K).hom x) = s.inv x at hx
  apply (ConcreteCategory.bijective_of_isIso (e.inv.app ⊤)).1
  have he := ConcreteCategory.congr_hom
    (congrArg (fun k : M ⟶ M => k.app ⊤) e.hom_inv_id) (s.inv x)
  change e.inv.app ⊤ (e.hom.app ⊤ (s.inv x)) = s.inv x at he
  exact he.trans hx.symm

omit [IsClosedImmersion i] in
/-- The actual affine ideal comparison sends the original kernel coordinate
to the tilde section of that same kernel element. -/
theorem idealAffineTildeIso_generator (U : Y.Opens) (hU : IsAffineOpen U)
    (x : RingHom.ker (i.app U).hom) :
    (idealAffineTildeIso i U hU).hom.app ⊤
      ((affineSpecSectionsIso (immersionIdealSheaf i) U hU).inv
        ((idealSectionsIso i U).inv x)) =
    (tilde.isoTop (R := Γ(Y, U))
      (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))).hom x := by
  exact affineTildeIso_generator_of_unit (B := Γ(Y, U))
    ((immersionIdealSheaf i).restrict hU.fromSpec)
    (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))
    (idealAffineTildeIso i U hU) (idealAffineSectionsIso i U hU)
    (idealAffineTildeIso_unit i U hU) x

/-- Evaluate the unit square while the sheaves and their original
isomorphisms remain abstract. Its conclusion retains the original sheaf
projections and affine-section coordinates, rather than replacing their
components by independently bundled additive-group morphisms. -/
theorem chartUnit_generator_of_unit_eq
    {X Y : Scheme.{0}} (i : X ⟶ Y) (U : Y.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen (i ⁻¹ᵁ U))
    (p : Spec Γ(X, i ⁻¹ᵁ U) ⟶ Spec Γ(Y, U))
    (M : Y.Modules) (F : X.Modules)
    (N : (Spec Γ(Y, U)).Modules) (P : (Spec Γ(X, i ⁻¹ᵁ U)).Modules)
    (K : ModuleCat.{0} Γ(Y, U))
    (η : M ⟶ (Scheme.Modules.pushforward i).obj F)
    (τ : ModuleCat.of Γ(Y, U) Γ(M, U) ≅ K)
    (e : F.restrict hV.fromSpec ≅ P)
    (t : M.restrict hU.fromSpec ≅ N)
    (a : (Scheme.Modules.pullback p).obj N ≅ P)
    (h : η.app U ≫
        (forget₂ (ModuleCat Γ(X, i ⁻¹ᵁ U)) AddCommGrpCat).map
          (affineSpecSectionsIso F (i ⁻¹ᵁ U) hV).inv ≫ e.hom.app ⊤ =
      (forget₂ (ModuleCat Γ(Y, U)) AddCommGrpCat).map
          (affineSpecSectionsIso M U hU).inv ≫ t.hom.app ⊤ ≫
        ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤ ≫
        a.hom.app ⊤)
    (x : K) (y : Γ(N, ⊤)) (z : Γ(P, ⊤))
    (ht : t.hom.app ⊤ ((affineSpecSectionsIso M U hU).inv (τ.inv x)) = y)
    (ha : a.hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤) y) = z) :
    e.hom.app ⊤
      ((affineSpecSectionsIso F (i ⁻¹ᵁ U) hV).inv (η.app U (τ.inv x))) = z := by
  have hx := ConcreteCategory.congr_hom h (τ.inv x)
  change e.hom.app ⊤
      ((affineSpecSectionsIso F (i ⁻¹ᵁ U) hV).inv (η.app U (τ.inv x))) =
    a.hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤)
        (t.hom.app ⊤ ((affineSpecSectionsIso M U hU).inv (τ.inv x)))) at hx
  exact hx.trans ((congrArg
    (fun w : Γ(N, ⊤) => a.hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤) w))
    ht).trans ha)

/-- A closed proof-producing application of the abstract sheaf-level unit
calculation. The public generator theorem below retains its explicit statement. -/
def conormalAffineSpecIso_generator_proof (U : Y.Opens) (hU : IsAffineOpen U)
    (x : RingHom.ker (i.app U).hom) :=
  chartUnit_generator_of_unit_eq (X := X) (Y := Y)
    i U hU (hU.preimage i) (Spec.map (i.app U))
    (immersionIdealSheaf i) (immersionConormalSheaf i)
    (tilde (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom)))
    ((Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom
        (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).obj
      (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
        (RingHom.ker (i.app U).hom).Cotangent)))
    (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))
    ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app (immersionIdealSheaf i))
    (idealSectionsIso i U)
    (conormalAffineSpecIso i U hU) (idealAffineTildeIso i U hU)
    (affineSourceConormalIso (i.app U) (i.app_surjective U hU))
    (conormalAffineSpecIso_unit i U hU) x
    ((tilde.isoTop (R := Γ(Y, U))
      (ModuleCat.of Γ(Y, U) (RingHom.ker (i.app U).hom))).hom x)
    ((((Scheme.Modules.pullbackPushforwardAdjunction
      (Spec.map (CommRingCat.ofHom
        (affineQuotientEquiv (i.app U) (i.app_surjective U hU)).toRingHom))).unit.app
      (tilde (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
        (RingHom.ker (i.app U).hom).Cotangent))).app ⊤)
      ((tilde.isoTop (R := CommRingCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom))
        (ModuleCat.of (Γ(Y, U) ⧸ RingHom.ker (i.app U).hom)
          (RingHom.ker (i.app U).hom).Cotangent)).hom
        ((RingHom.ker (i.app U).hom).toCotangent x)))
    (idealAffineTildeIso_generator i U hU x)
    (affineSourceConormalIso_generator (i.app U) (i.app_surjective U hU) x)

end ArithCoh.SerreLambda
