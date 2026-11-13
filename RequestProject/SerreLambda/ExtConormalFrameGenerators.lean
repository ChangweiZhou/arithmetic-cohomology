module

public import RequestProject.SerreLambda.ExtConormalFrameGeneratorCore

/-! Generator normalization for the original global conormal frame. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical
/-- A chart generator calculation whose target sheaf and target section
are literal parameters, independent of its canonical presentation. -/
theorem affineOpenChartIso_literalTarget {X Z : Scheme.{0}}
    (F : X.Modules) (U : X.Opens) (hU : IsAffineOpen U)
    (p : Spec Γ(X, U) ⟶ Z) (N : Z.Modules)
    (P : U.toScheme.Modules)
    (d : (Scheme.Modules.pullback (hU.isoSpec.hom ≫ p)).obj N ≅ P)
    (e : F.restrict hU.fromSpec ≅ (Scheme.Modules.pullback p).obj N)
    (q : F.restrict U.ι ≅ P)
    (hq : q.hom =
      (((Scheme.Modules.restrictFunctorCongr
        (show hU.isoSpec.hom ≫ hU.fromSpec = U.ι by
          simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).app F).symm ≪≫
      (Scheme.Modules.restrictFunctorComp hU.isoSpec.hom hU.fromSpec).app F ≪≫
      (Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapIso e ≪≫
      (Scheme.Modules.restrictFunctorIsoPullback hU.isoSpec.hom).app
        ((Scheme.Modules.pullback p).obj N) ≪≫
      (Scheme.Modules.pullbackComp hU.isoSpec.hom p).app N).hom ≫ d.hom)
    (s : Γ(F, U)) (z : Γ(N, ⊤)) (w : Γ(P, ⊤))
    (he : e.hom.app ⊤ ((affineSpecSectionsIso F U hU).inv s) =
      (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app ⊤) z)
    (hd : d.hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction (hU.isoSpec.hom ≫ p)).unit.app N).app ⊤) z) = w) :
    q.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) = w := by
  have hchain := affineOpenChartIso_chain_generator F U hU p N e s z he
  exact sectionMap_comp_generator
    (S := U.toScheme) (F.restrict U.ι)
    ((Scheme.Modules.pullback (hU.isoSpec.hom ≫ p)).obj N) P
    _ d.hom q.hom hq _ _ _ hchain hd

/-- Composition of a chart generator calculation with a literal finite-free
frame, retaining the original unrestricted input section. -/
theorem restrictionFrame_app_generator {X : Scheme.{0}} {F : X.Modules}
    {U : X.Opens} {G : U.toScheme.Modules} {n : ℕ}
    (q : F.restrict U.ι ≅ G)
    (e : G ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (t : F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (ht : t.hom = q.hom ≫ e.hom)
    (s : Γ(F, U)) (z : Γ(G, ⊤)) (b : Fin n)
    (hq : q.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) = z)
    (he : e.hom.app ⊤ z = (SheafOfModules.ιFree (R := (U.toScheme).ringCatSheaf) b).val.app (op ⊤)
      (1 : Γ(U.toScheme, ⊤))) :
    t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (SheafOfModules.ιFree (R := (U.toScheme).ringCatSheaf) b).val.app (op ⊤) (1 : Γ(U.toScheme, ⊤)) := by
  exact sectionMap_comp_generator (S := U.toScheme) (F.restrict U.ι) G
    (SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    q.hom e.hom t.hom ht _ _ _ hq he

/-- The additive-section form of the existing restriction-frame adapter.
Its conversion to linear section components is made only over abstract sheaves. -/
theorem restrictionFrameCoordinates_of_app_generator {X : Scheme.{0}} {F : X.Modules}
    {U : X.Opens} {n : ℕ}
    (t : F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (b : Fin n) (s : Γ(F, U))
    (h : t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (SheafOfModules.ιFree (R := (U.toScheme).ringCatSheaf) b).val.app (op ⊤) (1 : Γ(U.toScheme, ⊤))) :
    (moduleRankFrameOfRestrictionIso t).e U le_rfl s = Pi.single b 1 := by
  exact moduleRankFrameOfRestrictionIso_generator t b s h

/-- Section components of an arbitrary module-sheaf morphism have the
same underlying values before and after forgetting their linear structure. -/
theorem moduleHom_val_app_of_app {S : Scheme.{0}} {M N : S.Modules}
    (φ : M ⟶ N) (U : S.Opens) (s : Γ(M, U)) (z : Γ(N, U))
    (h : φ.app U s = z) : φ.val.app (op U) s = z := h

/-- Normalize an explicitly supplied existing rank frame. Its identity with
the restriction-derived frame is proved before concrete specialization. -/
theorem restrictionFrameCoordinates_literalFrame {X : Scheme.{0}} {F : X.Modules}
    {U : X.Opens} {n : ℕ}
    (t : F.restrict U.ι ≅ SheafOfModules.free (R := U.toScheme.ringCatSheaf) (Fin n))
    (E : ModuleRankFrameOn F U n) (hE : E = moduleRankFrameOfRestrictionIso t)
    (b : Fin n) (s : Γ(F, U))
    (h : t.hom.app ⊤ (F.presheaf.map (eqToHom U.ι_image_top).op s) =
      (SheafOfModules.ιFree (R := (U.toScheme).ringCatSheaf) b).val.app (op ⊤) (1 : Γ(U.toScheme, ⊤))) :
    E.e U le_rfl s = Pi.single b 1 := by
  subst E
  exact restrictionFrameCoordinates_of_app_generator t b s h

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c) [(immersionIdealSheaf i).IsQuasicoherent]

/-- Identity presentation of the existing chart conormal sheaf. -/
def atlasConormalPresentationIso (j : A.ι) :
    (Scheme.Modules.pullback
      (((A.affine j).preimage i).isoSpec.hom ≫
        Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).obj
          (A.quotientConormalSheaf j) ≅ A.conormalSheaf j := Iso.refl _

theorem atlasConormalPresentationIso_hom (j : A.ι) :
    (atlasConormalPresentationIso A j).hom = 𝟙 (A.conormalSheaf j) := rfl

/-- The presentation identity preserves the actual source-chart unit. -/
theorem atlasConormalPresentationIso_unit (j : A.ι)
    (z : Γ(A.quotientConormalSheaf j, ⊤)) :
    (atlasConormalPresentationIso A j).hom.app ⊤
      ((((Scheme.Modules.pullbackPushforwardAdjunction
        (((A.affine j).preimage i).isoSpec.hom ≫
          Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).unit.app
            (A.quotientConormalSheaf j)).app ⊤) z) =
      (((Scheme.Modules.pullbackPushforwardAdjunction (A.sourceChartMap j)).unit.app
        (A.quotientConormalSheaf j)).app ⊤) z := by
  rw [atlasConormalPresentationIso_hom]
  rfl

theorem globalConormalChartIso_hom_presentation (j : A.ι) :
    (A.globalConormalChartIso j).hom =
      (((Scheme.Modules.restrictFunctorCongr
          (show ((A.affine j).preimage i).isoSpec.hom ≫
              ((A.affine j).preimage i).fromSpec = (i ⁻¹ᵁ A.U j).ι by
            simp only [IsAffineOpen.fromSpec, Iso.hom_inv_id_assoc])).app
            (immersionConormalSheaf i)).symm ≪≫
        (Scheme.Modules.restrictFunctorComp ((A.affine j).preimage i).isoSpec.hom
          ((A.affine j).preimage i).fromSpec).app (immersionConormalSheaf i) ≪≫
        (Scheme.Modules.restrictFunctor ((A.affine j).preimage i).isoSpec.hom).mapIso
          (conormalAffineSpecIso i (A.U j) (A.affine j)) ≪≫
        (Scheme.Modules.restrictFunctorIsoPullback
          ((A.affine j).preimage i).isoSpec.hom).app
          ((Scheme.Modules.pullback
            (Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).obj
              (A.quotientConormalSheaf j)) ≪≫
        (Scheme.Modules.pullbackComp ((A.affine j).preimage i).isoSpec.hom
          (Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))).app
            (A.quotientConormalSheaf j)).hom ≫ (atlasConormalPresentationIso A j).hom := by
  rw [atlasConormalPresentationIso_hom]
  exact (Category.comp_id (A.globalConormalChartIso j).hom).symm.trans
    (congrArg (fun k => k ≫ 𝟙 (A.conormalSheaf j)) (globalConormalChartIso_hom A j))

/-- Closed proof of the original chart's literal class generator, retaining
the section-carrier presentation selected by the abstract canonical calculation. -/
def globalConormalChartIso_class_proof_literal (j : A.ι) (x : A.ideal j) :=
  affineOpenChartIso_literalTarget
    (X := X) (Z := Spec (A.quotientRing j))
    (immersionConormalSheaf i) (i ⁻¹ᵁ A.U j) ((A.affine j).preimage i)
    (Spec.map (CommRingCat.ofHom (A.quotientRingEquiv j).toRingHom))
    (A.quotientConormalSheaf j) (A.conormalSheaf j) (atlasConormalPresentationIso A j)
    (conormalAffineSpecIso i (A.U j) (A.affine j))
    (A.globalConormalChartIso j) (globalConormalChartIso_hom_presentation A j)
    _ _ _ (conormalAffineSpecIso_generator i (A.U j) (A.affine j) x)
    (atlasConormalPresentationIso_unit A j
      ((tilde.isoTop (ModuleCat.of (A.quotientRing j) (A.conormal j))).hom
        ((A.ideal j).toCotangent x)))

/-- Closed proof-producing composition for the original frame, using only
the original chart and basis-normalized free comparison. -/
def globalConormalFrame_equation_generator_proof (j : A.ι) (b : Fin c) :=
  restrictionFrame_app_generator
    (X := X) (F := immersionConormalSheaf i) (U := i ⁻¹ᵁ A.U j)
    (G := A.conormalSheaf j) (n := c)
    (A.globalConormalChartIso j) (A.conormalSheafFreeIso j)
    (A.globalConormalFrame j) (globalConormalFrame_hom A j)
    _ _ b
    (globalConormalChartIso_class_proof_literal A j (atlasEquationKernel A j b))
    (conormalSheafFreeIso_class_generator A j (atlasEquationKernel A j b) b
      (atlasConormalBasis_equation_repr A j b))

/-- The existing global conormal rank frame has the actual atlas equations
as its ordered coordinate generators. -/
theorem globalConormalFrame_equation_coordinates (j : A.ι) (b : Fin c) :
    @ModuleRankFrameOn.e X (immersionConormalSheaf i) (i ⁻¹ᵁ A.U j) c
      (moduleRankFrameOfRestrictionIso
        (X := X) (F := immersionConormalSheaf i) (U := i ⁻¹ᵁ A.U j) (n := c)
        (A.globalConormalFrame j))
      (i ⁻¹ᵁ A.U j) le_rfl
        (immersionConormalClassSection i (A.U j)
          (atlasEquationKernel A j b)) =
      Pi.single b 1 := by
  have hgen := globalConormalFrame_equation_generator_proof A j b
  have actualResult := restrictionFrameCoordinates_literalFrame
    (X := X) (U := i ⁻¹ᵁ A.U j) (F := immersionConormalSheaf i) (n := c)
    (A.globalConormalFrame j)
    (moduleRankFrameOfRestrictionIso
      (X := X) (F := immersionConormalSheaf i) (U := i ⁻¹ᵁ A.U j) (n := c)
      (A.globalConormalFrame j)) rfl b _ hgen
  exact actualResult


end ArithCoh.SerreLambda
