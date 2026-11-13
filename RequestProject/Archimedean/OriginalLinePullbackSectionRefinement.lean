import RequestProject.Archimedean.OriginalConormalFrameRefinement
import RequestProject.Archimedean.OriginalPullbackSectionComposition

/-! Canonical source restriction on genuine original pullback-unit sections.
This isolates the comparison before substituting the actual refined chart. -/
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Geom

namespace ArithCoh.Archimedean.ActualOmegaTensorRefinement

theorem pullbackSectionTop_map
    {X Y : Scheme.{0}} (p : X ⟶ Y) {M N : Y.Modules} (u : M ⟶ N)
    (W : Y.Opens) (hW : ⊤ ≤ p ⁻¹ᵁ W) (s : Γ(M, W)) :
    ((Scheme.Modules.pullback p).map u).app ⊤ (pullbackSectionTop p M W hW s) =
      pullbackSectionTop p N W hW (u.app W s) := by
  have hn := congrArg (fun v => v.app W s)
    ((Scheme.Modules.pullbackPushforwardAdjunction p).unit.naturality u)
  change (((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app N).app W
    (u.app W s)) = ((Scheme.Modules.pullback p).map u).app (p ⁻¹ᵁ W)
      ((((Scheme.Modules.pullbackPushforwardAdjunction p).unit.app M).app W) s) at hn
  rw [pullbackProjection_sectionTop, ← hn]
  rfl

/- These canonical calculations expose the actual comparisons used by
`refinedLinePullbackIso`; they introduce no new geometric transport. -/
def linePullbackIsoAux {X Y Z : Scheme.{0}}
    (j : X ⟶ Y) [IsOpenImmersion j] (q : Y ⟶ Z) (M : Z.Modules) :
    ((Scheme.Modules.pullback q).obj M).restrict j ≅
      (Scheme.Modules.pullback (j ≫ q)).obj M :=
  (Scheme.Modules.restrictFunctorIsoPullback j).app _ ≪≫
    (Scheme.Modules.pullbackComp j q).app M

def lineRestrictionIsoAux {X Y Z : Scheme.{0}}
    (p : X ⟶ Y) (j : Y ⟶ Z) (jB : X ⟶ Z)
    [IsOpenImmersion p] [IsOpenImmersion j] [IsOpenImmersion jB]
    (hj : jB = p ≫ j) (G : Z.Modules) :
    G.restrict jB ≅ (G.restrict j).restrict p :=
  (Scheme.Modules.restrictFunctorCongr hj).app G ≪≫
    (Scheme.Modules.restrictFunctorComp p j).app G

theorem linePullbackIsoAux_comp {V X Y Z : Scheme.{0}}
    (p : V ⟶ X) (j : X ⟶ Y) [IsOpenImmersion p] [IsOpenImmersion j]
    (q : Y ⟶ Z) (M : Z.Modules) :
    (linePullbackIsoAux (p ≫ j) q M).hom =
      (Scheme.Modules.restrictFunctorComp p j).hom.app
          ((Scheme.Modules.pullback q).obj M) ≫
        (Scheme.Modules.restrictFunctorIsoPullback p).hom.app
          (((Scheme.Modules.pullback q).obj M).restrict j) ≫
        (Scheme.Modules.pullback p).map (linePullbackIsoAux j q M).hom ≫
        (Scheme.Modules.pullbackComp p (j ≫ q)).hom.app M := by
  simp only [linePullbackIsoAux, Iso.trans_hom, Iso.app_hom, Functor.map_comp]
  rw [originalRestrictPullback_comp]
  simp only [Category.assoc]
  rw [(Scheme.Modules.restrictFunctorIsoPullback p).hom.naturality_assoc]
  rw [originalPullbackComp_assoc]

theorem linePullbackSectionTop_refinement {V X Y Z : Scheme.{0}}
    (p : V ⟶ X) (j : X ⟶ Y) (jB : V ⟶ Y)
    [IsOpenImmersion p] [IsOpenImmersion j] [IsOpenImmersion jB]
    (q : Y ⟶ Z) (M : Z.Modules) (hj : jB = p ≫ j)
    (hQ : jB ≫ q = p ≫ (j ≫ q))
    (W : Z.Opens) (hT : ⊤ ≤ (j ≫ q) ⁻¹ᵁ W)
    (hB : ⊤ ≤ (jB ≫ q) ⁻¹ᵁ W) (s : Γ(M, W)) :
    ((lineRestrictionIsoAux p j jB hj ((Scheme.Modules.pullback q).obj M)).hom ≫
      (Scheme.Modules.restrictFunctorIsoPullback p).hom.app
        (((Scheme.Modules.pullback q).obj M).restrict j)).app ⊤
        ((linePullbackIsoAux jB q M).inv.app ⊤
          (pullbackSectionTop (jB ≫ q) M W hB s)) =
      pullbackSectionTop p (((Scheme.Modules.pullback q).obj M).restrict j) ⊤
        (by simp only [Scheme.Hom.preimage_top]; exact le_rfl)
        ((linePullbackIsoAux j q M).inv.app ⊤
          (pullbackSectionTop (j ≫ q) M W hT s)) := by
  let IT := linePullbackIsoAux j q M
  let IB := linePullbackIsoAux jB q M
  let R := lineRestrictionIsoAux p j jB hj ((Scheme.Modules.pullback q).obj M)
  let D := R ≪≫ (Scheme.Modules.restrictFunctorIsoPullback p).app
    (((Scheme.Modules.pullback q).obj M).restrict j)
  let A := (Scheme.Modules.pullback p).mapIso IT ≪≫
    (Scheme.Modules.pullbackComp p (j ≫ q)).app M
  let Q := (Scheme.Modules.pullbackCongr hQ).app M
  have hc : IB.hom ≫ Q.hom = D.hom ≫ A.hom := by
    subst jB
    have he (G : Y.Modules) :
        (Scheme.Modules.restrictFunctorCongr
          (rfl : p ≫ j = p ≫ j)).hom.app G = 𝟙 _ := by
      apply Scheme.Modules.hom_ext
      intro U
      simp only [Scheme.Modules.restrictFunctorCongr_hom_app_app,
        eqToHom_refl, op_id, Scheme.Modules.Hom.id_app]
      rw [G.presheaf.map_id]
      rfl
    have hp : (Scheme.Modules.pullbackCongr hQ).hom.app M = 𝟙 _ := by
      simp [Scheme.Modules.pullbackCongr]
    simpa only [IB, IT, Q, D, R, A, lineRestrictionIsoAux,
      Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
      he, hp, Category.id_comp, Category.comp_id, Category.assoc]
      using linePullbackIsoAux_comp p j q M
  have hi : IB.inv ≫ D.hom = Q.hom ≫ A.inv := by
    apply (cancel_mono A.hom).mp
    calc
      (IB.inv ≫ D.hom) ≫ A.hom = IB.inv ≫ (D.hom ≫ A.hom) := Category.assoc _ _ _
      _ = IB.inv ≫ (IB.hom ≫ Q.hom) := by rw [← hc]
      _ = Q.hom := by simp
      _ = (Q.hom ≫ A.inv) ≫ A.hom := by simp [Category.assoc]
  have hcomp : ⊤ ≤ (p ≫ (j ≫ q)) ⁻¹ᵁ W := by rw [← hQ]; exact hB
  have hs := congrArg
    (fun v : (Scheme.Modules.pullback (jB ≫ q)).obj M ⟶
        (Scheme.Modules.pullback p).obj
          (((Scheme.Modules.pullback q).obj M).restrict j) =>
      v.app ⊤ (pullbackSectionTop (jB ≫ q) M W hB s)) hi
  change D.hom.app ⊤
      (IB.inv.app ⊤ (pullbackSectionTop (jB ≫ q) M W hB s)) =
    ((Scheme.Modules.pullback p).map IT.inv).app ⊤
      (((Scheme.Modules.pullbackComp p (j ≫ q)).inv.app M).app ⊤
        (((Scheme.Modules.pullbackCongr hQ).hom.app M).app ⊤
          (pullbackSectionTop (jB ≫ q) M W hB s))) at hs
  rw [pullbackSectionTop_congr hQ M W hB hcomp s,
    pullbackSectionTop_comp p (j ≫ q) M W hT hcomp s,
    pullbackSectionTop_map] at hs
  exact hs


end ArithCoh.Archimedean.ActualOmegaTensorRefinement
