import RequestProject.Archimedean.H1BaseChange.AffineOpenPullbackSections

/-! Unit normalization for the actual affine-open pullback section comparison.
All section maps below are original restriction and adjunction-unit maps. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.Archimedean.H1BaseChange
universe u

theorem fromSpec_image_top {Y : Scheme.{u}} {U : Y.Opens}
    (hU : IsAffineOpen U) : hU.fromSpec ''ᵁ ⊤ = U := by
  rw [Scheme.Hom.image_top_eq_opensRange, hU.opensRange_fromSpec]

/-- The affine section identification is the original equality restriction. -/
theorem affineOpenSectionsIso_hom {Y : Scheme.{u}} (N : Y.Modules)
    (U : Y.Opens) (hU : IsAffineOpen U)
    (t : (moduleSpecΓFunctor (R := Γ(Y, U))).obj (N.restrict hU.fromSpec)) :
    (affineOpenSectionsIso N U hU).hom t =
      N.presheaf.map (eqToHom (fromSpec_image_top hU).symm).op t := by
  change (N.presheaf.map _ ≫ N.presheaf.map _ ≫ N.presheaf.map _) t = _
  simp only [← Functor.map_comp]
  congr 2


def unitTop {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
    (U : Y.Opens) (h : ⊤ ≤ f ⁻¹ᵁ U) (s : Γ(N, U)) :
    Γ((Scheme.Modules.pullback f).obj N, ⊤) :=
  ((Scheme.Modules.pullback f).obj N).presheaf.map (homOfLE h).op
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U s)

theorem unitTop_map {X Y : Scheme.{u}} (f : X ⟶ Y) (N : Y.Modules)
    {P : X.Modules} (q : (Scheme.Modules.pullback f).obj N ⟶ P)
    (U : Y.Opens) (h : ⊤ ≤ f ⁻¹ᵁ U) (s : Γ(N, U)) :
    q.app ⊤ (unitTop f N U h s) =
      P.presheaf.map (homOfLE h).op
        (q.app (f ⁻¹ᵁ U)
          (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U s)) := by
  exact congrArg
    (fun z => z (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U s))
    (q.mapPresheaf.naturality (homOfLE h).op)

theorem comp_unit_section {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (N : Z.Modules) (U : Z.Opens) (s : Γ(N, U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app N).app ((f ≫ g) ⁻¹ᵁ U)
      (((Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)).unit.app N).app U s) =
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
      ((Scheme.Modules.pullback g).obj N)).app (g ⁻¹ᵁ U)
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).app U s) := by
  exact congrArg
    (fun q : N ⟶ (Scheme.Modules.pushforward (f ≫ g)).obj
      ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj N)) => q.app U s)
    (originalPullbackComp_unit f g N)

theorem unitTop_comp {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (N : Z.Modules)
    (U : Z.Opens) (h : ⊤ ≤ (f ≫ g) ⁻¹ᵁ U) (s : Γ(N, U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app N).app ⊤
      (unitTop (f ≫ g) N U h s) =
    unitTop f ((Scheme.Modules.pullback g).obj N) (g ⁻¹ᵁ U) h
      (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).app U s) := by
  rw [unitTop_map, comp_unit_section]
  rfl

theorem unit_restrict {X Y : Scheme.{u}} (f : X ⟶ Y)
    {V U : Y.Opens} (h : V ≤ U) (N : Y.Modules) (s : Γ(N, U)) :
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app V
      (N.presheaf.map (homOfLE h).op s) =
    ((Scheme.Modules.pullback f).obj N).presheaf.map
      ((TopologicalSpace.Opens.map f.base).map (homOfLE h)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U s) := by
  exact congrArg (fun q => q s)
    (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).mapPresheaf.naturality
      (homOfLE h).op)

theorem unitTop_comp_full {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (N : Z.Modules)
    (U : Z.Opens) (hg : ⊤ ≤ g ⁻¹ᵁ U) (hfg : ⊤ ≤ (f ≫ g) ⁻¹ᵁ U) (s : Γ(N, U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app N).app ⊤
      (unitTop (f ≫ g) N U hfg s) =
    unitTop f ((Scheme.Modules.pullback g).obj N) ⊤ le_top
      (unitTop g N U hg s) := by
  rw [unitTop_map, comp_unit_section]
  unfold unitTop
  rw [unit_restrict]
  change _ =
    (((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj N)).presheaf.map
      (homOfLE _).op ≫
     ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj N)).presheaf.map
      (homOfLE _).op) _
  rw [← Functor.map_comp]
  congr 2

theorem unitTop_natural {X Y : Scheme.{u}} (f : X ⟶ Y)
    {N P : Y.Modules} (q : N ⟶ P) (U : Y.Opens)
    (h : ⊤ ≤ f ⁻¹ᵁ U) (s : Γ(N, U)) :
    ((Scheme.Modules.pullback f).map q).app ⊤ (unitTop f N U h s) =
      unitTop f P U h (q.app U s) := by
  rw [unitTop_map]
  unfold unitTop
  congr 1
  exact (congrArg
    (fun z : N ⟶ (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pullback f).obj P) =>
      z.app U s)
    ((Scheme.Modules.pullbackPushforwardAdjunction f).unit.naturality q)).symm

theorem unitTop_congr {X Y : Scheme.{u}} {f g : X ⟶ Y} (hf : f = g)
    (N : Y.Modules) (U : Y.Opens) (h : ⊤ ≤ f ⁻¹ᵁ U)
    (h' : ⊤ ≤ g ⁻¹ᵁ U) (s : Γ(N, U)) :
    ((Scheme.Modules.pullbackCongr hf).hom.app N).app ⊤ (unitTop f N U h s) =
      unitTop g N U h' s := by
  subst g
  rfl

/-- The inverse affine section identification is the original restriction of
the actual fromSpec pullback unit. -/
theorem affineOpenSectionsIso_inv_unitTop {Y : Scheme.{u}} (N : Y.Modules)
    (U : Y.Opens) (hU : IsAffineOpen U) (s : Γ(N, U)) :
    (affineOpenSectionsIso N U hU).inv s =
      ((Scheme.Modules.restrictFunctorIsoPullback hU.fromSpec).inv.app N).app ⊤
        (unitTop hU.fromSpec N U (by rw [hU.fromSpec_preimage_self]) s) := by
  apply (affineOpenSectionsIso N U hU).toLinearEquiv.injective
  change (affineOpenSectionsIso N U hU).hom ((affineOpenSectionsIso N U hU).inv s) =
    (affineOpenSectionsIso N U hU).hom _
  rw [Iso.inv_hom_id_apply, affineOpenSectionsIso_hom,
    unitTop_map, originalRestrictPullback_unit_section]
  change s = (N.presheaf.map _ ≫ N.presheaf.map _ ≫ N.presheaf.map _) s
  simp only [← Functor.map_comp]
  calc
    s = N.presheaf.map (𝟙 (op U)) s :=
      (congrArg (fun k : Γ(N, U) ⟶ Γ(N, U) => k s) (N.presheaf.map_id (op U))).symm
    _ = _ := congrArg (fun k : op U ⟶ op U => N.presheaf.map k s)
      (Subsingleton.elim _ _)


theorem iso_inv_hom_app {X : Scheme.{u}} {M N : X.Modules}
    (e : M ≅ N) (U : X.Opens) (s : Γ(N, U)) :
    e.hom.app U (e.inv.app U s) = s := by
  exact congrArg (fun q : N ⟶ N => q.app U s) e.inv_hom_id

theorem unitTop_comp_hom {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (N : Z.Modules)
    (U : Z.Opens) (h : ⊤ ≤ (f ≫ g) ⁻¹ᵁ U) (s : Γ(N, U)) :
    ((Scheme.Modules.pullbackComp f g).hom.app N).app ⊤
      (unitTop f ((Scheme.Modules.pullback g).obj N) (g ⁻¹ᵁ U) h
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).app U s)) =
      unitTop (f ≫ g) N U h s := by
  rw [← unitTop_comp f g N U h s]
  exact iso_inv_hom_app ((Scheme.Modules.pullbackComp f g).app N) ⊤ _

theorem affinePullbackSectionsUnit_eq_unitTop {B A : CommRingCat.{u}}
    (φ : B ⟶ A) (N : (Spec B).Modules)
    (s : (moduleSpecΓFunctor (R := B)).obj N) :
    affinePullbackSectionsUnit φ N s =
      unitTop (Spec.map φ) N ⊤ le_top s := by
  unfold unitTop
  rw [show (homOfLE (le_top : ⊤ ≤ (Spec.map φ) ⁻¹ᵁ ⊤)).op = 𝟙 (op ⊤) from
    Subsingleton.elim _ _]
  exact (congrArg
    (fun k => k (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)).unit.app N).app ⊤ s))
    (((Scheme.Modules.pullback (Spec.map φ)).obj N).presheaf.map_id (op ⊤))).symm


theorem fromSpec_unitTop_comp {X Y : Scheme.{u}}
    (f : X ⟶ Y) (N : Y.Modules) (U : Y.Opens)
    (hV : IsAffineOpen (f ⁻¹ᵁ U)) (s : Γ(N, U)) :
    ((Scheme.Modules.pullbackComp hV.fromSpec f).hom.app N).app ⊤
      (unitTop hV.fromSpec ((Scheme.Modules.pullback f).obj N) (f ⁻¹ᵁ U)
        (by rw [hV.fromSpec_preimage_self])
        (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app N).app U s)) =
    unitTop (hV.fromSpec ≫ f) N U
      (by rw [Scheme.Hom.comp_preimage, hV.fromSpec_preimage_self]) s :=
  unitTop_comp_hom hV.fromSpec f N U
    (by rw [Scheme.Hom.comp_preimage, hV.fromSpec_preimage_self]) s

theorem fromSpec_unitTop_square {X Y : Scheme.{u}}
    (f : X ⟶ Y) (N : Y.Modules) (U : Y.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen (f ⁻¹ᵁ U)) (s : Γ(N, U)) :
    ((Scheme.Modules.pullbackCongr (affineOpenPullback_square f U hU hV)).hom.app N).app ⊤
      (unitTop (hV.fromSpec ≫ f) N U
        (by rw [Scheme.Hom.comp_preimage, hV.fromSpec_preimage_self]) s) =
    unitTop (Spec.map (f.app U) ≫ hU.fromSpec) N U
      (by rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self,
        Scheme.Hom.preimage_top]) s :=
  unitTop_congr (affineOpenPullback_square f U hU hV) N U _ _ s

theorem fromSpec_unitTop_comp_full {X Y : Scheme.{u}}
    (f : X ⟶ Y) (N : Y.Modules) (U : Y.Opens)
    (hU : IsAffineOpen U) (s : Γ(N, U)) :
    ((Scheme.Modules.pullbackComp (Spec.map (f.app U)) hU.fromSpec).inv.app N).app ⊤
      (unitTop (Spec.map (f.app U) ≫ hU.fromSpec) N U
        (by rw [Scheme.Hom.comp_preimage, hU.fromSpec_preimage_self,
          Scheme.Hom.preimage_top]) s) =
    unitTop (Spec.map (f.app U)) ((Scheme.Modules.pullback hU.fromSpec).obj N) ⊤ le_top
      (unitTop hU.fromSpec N U (by rw [hU.fromSpec_preimage_self]) s) :=
  unitTop_comp_full (Spec.map (f.app U)) hU.fromSpec N U _ _ s


end ArithCoh.Archimedean.H1BaseChange
