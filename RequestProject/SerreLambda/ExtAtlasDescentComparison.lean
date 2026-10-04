module

public import RequestProject.SerreLambda.ExtAtlasTransitionSections
public import RequestProject.SerreLambda.ExtAtlasRestrictionIsomorphism
public import RequestProject.SerreLambda.ExtAtlasFrameRestriction
public import RequestProject.SerreLambda.ExtDescentChartFrames

/-! Descent of the original local Ext sheaves through their actual source
restrictions, followed by comparison with the existing S5B normal line. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace ArithCoh.SerreLambda
open ArithCoh.RelativeCanonical ArithCoh.Geom

section Category
variable {C D : Type*} [Category C] [Category D]

/-- Equal transitions of two genuine frames give the same comparison. -/
theorem frameComparison_eq_of_common_transition {E L O : C}
    (e₁ e₂ : E ≅ O) (g₁ g₂ : L ≅ O) (m : O ⟶ O)
    (he : e₁.hom = e₂.hom ≫ m) (hg : g₁.hom = g₂.hom ≫ m) :
    e₁ ≪≫ g₁.symm = e₂ ≪≫ g₂.symm := by
  apply Iso.ext
  apply (cancel_mono g₁.hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [Iso.inv_hom_id, Category.comp_id, hg, Iso.inv_hom_id_assoc]
  exact he

/-- The canonical refinement comparison is the comparison of the two
actual refined frames, using the independently proved restriction square. -/
theorem frameComparison_refinement (F : C ⥤ D) {E L O : C} {E' L' O' : D}
    (e : E ≅ O) (g : L ≅ O) (δ : F.obj E ≅ E') (κ : F.obj L ≅ L')
    (u : F.obj O ≅ O') (e' : E' ≅ O')
    (h : F.map e.hom ≫ u.hom = δ.hom ≫ e'.hom) :
    δ.symm ≪≫ F.mapIso (e ≪≫ g.symm) ≪≫ κ =
      e' ≪≫ (κ.symm ≪≫ F.mapIso g ≪≫ u).symm := by
  have hh := congrArg (fun k => δ.inv ≫ k ≫ u.inv) h
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id,
    Iso.inv_hom_id_assoc] at hh
  apply Iso.ext
  simpa only [Iso.trans_hom, Iso.symm_hom, Iso.trans_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Functor.map_comp, Category.assoc] using
    congrArg (fun k => k ≫ F.map g.inv ≫ κ.hom) hh

end Category

/-- A chart cocycle is determined by its transition sections. -/
theorem chartCocycle_eq_of_transition {S : Scheme.{0}} {ι : Type}
    {U : ι → S.Opens} (g h : ChartCocycle U)
    (e : g.transition = h.transition) : g = h := by
  cases g
  cases h
  cases e
  rfl

variable {X Y : Scheme.{0}} {i : X ⟶ Y} [IsClosedImmersion i] {c : ℕ}
    (A : RegularImmersionAtlas i c) [(immersionIdealSheaf i).IsQuasicoherent]

/-- The original actual Ext frame gives the local identification with the
sheaf glued from actual Ext transition sections. -/
def atlasExtDescentChartIso (j : A.ι) :
    atlasChartExtSheaf A j ≅ (atlasExtDescentLine A).restrict (atlasConormalCover A j).ι :=
  atlasChartExtSheafFrame A j ≪≫ (chartRestrictIso (atlasExtCocycle A) j).symm

/-- The comparison on the actual common affine Ext sheaf,
using the proved inverse of the genuine source-open restriction map. -/
def atlasExtDescentRefinedIso (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    atlasRefinedExtSheaf A V hV ≅ (atlasExtDescentLine A).restrict (i ⁻¹ᵁ V).ι :=
  (atlasExtSourceRestrictionIso A j hV h).symm ≪≫
    (Scheme.Modules.pullback (X.homOfLE (i.preimage_mono h))).mapIso
      (atlasExtDescentChartIso A j) ≪≫
    sourceOpenRestrictionPullbackIso (atlasExtDescentLine A) (i.preimage_mono h)

/-- Rewrite the local Ext identification as a comparison of its
actual refined Ext frame and the original glued-line chart frame. -/
theorem atlasExtDescentRefinedIso_eq_frames (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    atlasExtDescentRefinedIso A j hV h =
      atlasRefinedExtSheafFrame A j hV h ≪≫
        (chartRefinedFrame (atlasExtCocycle A) j (i.preimage_mono h)).symm := by
  have actualResult := frameComparison_refinement
    (Scheme.Modules.pullback (X.homOfLE (i.preimage_mono h)))
    (atlasChartExtSheafFrame A j) (chartRestrictIso (atlasExtCocycle A) j)
    (atlasExtSourceRestrictionIso A j hV h)
    (sourceOpenRestrictionPullbackIso (atlasExtDescentLine A) (i.preimage_mono h))
    (pullbackUnitIso (X.homOfLE (i.preimage_mono h)))
    (atlasRefinedExtSheafFrame A j hV h)
    (atlasChartExtSheafFrame_restriction A j hV h)
  exact actualResult

/-- The local identifications of the original Ext sheaves agree on every
common affine refinement, through their actual restriction isomorphisms. -/
theorem atlasExtDescentRefinedIso_independent (j k : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k) :
    atlasExtDescentRefinedIso A j hV hj = atlasExtDescentRefinedIso A k hV hk := by
  let s := (i ⁻¹ᵁ V).topIso.inv (atlasExtTransitionValue A j k hV hj hk)
  let m := unitGlobalSectionMul (i ⁻¹ᵁ V).toScheme s
  have he := atlasRefinedExtSheafFrame_transition A j k hV hj hk
  have hg := chartRefinedFrame_transition (atlasExtCocycle A) j k
    (i.preimage_mono hj) (i.preimage_mono hk) m (by
      intro x
      change (unitGlobalSectionMul (i ⁻¹ᵁ V).toScheme s).val.app (op ⊤) x = _
      rw [unitGlobalSectionMul_top]
      change s * x = (i ⁻¹ᵁ V).topIso.inv
        (resO (le_inf (i.preimage_mono hj) (i.preimage_mono hk))
          (atlasExtTransitionSection A j k)) * x
      rw [atlasExtTransitionSection_restrict])
  rw [atlasExtDescentRefinedIso_eq_frames, atlasExtDescentRefinedIso_eq_frames]
  exact frameComparison_eq_of_common_transition
    (atlasRefinedExtSheafFrame A j hV hj) (atlasRefinedExtSheafFrame A k hV hk)
    (chartRefinedFrame (atlasExtCocycle A) j (i.preimage_mono hj))
    (chartRefinedFrame (atlasExtCocycle A) k (i.preimage_mono hk)) m he hg

/-- The cocycle obtained by gluing actual Yoneda coordinates equals the
existing normal-determinant cocycle of the original conormal frames. -/
theorem atlasExtCocycle_eq_normal :
    atlasExtCocycle A =
      normalDeterminantCocycle (atlasConormalCover A) (atlasConormalCoordinates A) := by
  have h : (atlasExtCocycle A).transition =
      (normalDeterminantCocycle (atlasConormalCover A)
        (atlasConormalCoordinates A)).transition := by
    funext j k
    exact atlasExtTransitionSection_eq_normal A j k
  exact chartCocycle_eq_of_transition _ _ h

/-- Comparison of the line glued from actual local Ext data with the
existing S5B normal-determinant line, for this regular-immersion atlas. -/
def atlasExtDescentNormalIso :
    atlasExtDescentLine A ≅
      normalDeterminantLine (atlasConormalCover A) (atlasConormalCoordinates A) :=
  eqToIso (congrArg (chartModule (atlasConormalCover A)) (atlasExtCocycle_eq_normal A))

/-- The actual original chart Ext sheaf identifies with the restriction
of the existing normal-determinant line. -/
def atlasChartExtNormalLineIso (j : A.ι) :
    atlasChartExtSheaf A j ≅
      (normalDeterminantLine (atlasConormalCover A)
        (atlasConormalCoordinates A)).restrict (atlasConormalCover A j).ι :=
  atlasExtDescentChartIso A j ≪≫
    (Scheme.Modules.restrictFunctor (atlasConormalCover A j).ι).mapIso
      (atlasExtDescentNormalIso A)

/-- The comparison to the existing normal line on an actual common
refinement, through the genuine Ext restriction isomorphism. -/
def atlasRefinedExtNormalLineIso (j : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (h : V ≤ A.U j) :
    atlasRefinedExtSheaf A V hV ≅
      (normalDeterminantLine (atlasConormalCover A)
        (atlasConormalCoordinates A)).restrict (i ⁻¹ᵁ V).ι :=
  atlasExtDescentRefinedIso A j hV h ≪≫
    (Scheme.Modules.restrictFunctor (i ⁻¹ᵁ V).ι).mapIso (atlasExtDescentNormalIso A)

/-- The actual local Ext comparisons to the existing S5B normal line agree
on every common affine refinement. -/
theorem atlasRefinedExtNormalLineIso_independent (j k : A.ι) {V : Y.Opens}
    (hV : IsAffineOpen V) (hj : V ≤ A.U j) (hk : V ≤ A.U k) :
    atlasRefinedExtNormalLineIso A j hV hj = atlasRefinedExtNormalLineIso A k hV hk := by
  unfold atlasRefinedExtNormalLineIso
  rw [atlasExtDescentRefinedIso_independent A j k hV hj hk]

end ArithCoh.SerreLambda
