module

public import RequestProject.SerreLambda.CommonTwistDualTotalMaps

/-! Literal comparison of the two concrete omega-dual sheaf total maps with
the frozen transposed Laurent maps. Both sides use the original dual sign
s3bDualColumnSign, which cancels because the maps retain each column. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Finset
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.Laurent ArithCoh.TwistGeneration ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (φ : F ⟶ G) (hN : 0 < N)

/-- The actual Left dual sheaf total is the frozen Laurent comparison,
with its original normalization and no added scalar. -/
theorem commonTwistDualTotalLeft_naturality :
    commonTwistDualCechLeft R N F G φ hN ≫ (commonTwistDualTotalIso R N F G φ hN).hom =
      (s3bSerreDualTotalIso R N F hN).hom ≫
        serreCechTotalMap R N (commonTwistDualSheafLeftZ R N F G φ) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (serreCechTotalComponentsEquiv R N (commonTwistDualTotalExtended R N F G φ) k).injective
  funext p
  change (serreCechComponentProjection R N (commonTwistDualTotalExtended R N F G φ) k p).hom
      (commonTwistDualTotalEquiv R N F G φ hN k
        (((commonTwistDualCechLeft R N F G φ hN).f k).hom x)) =
    (serreCechComponentProjection R N (commonTwistDualTotalExtended R N F G φ) k p).hom
      (((serreCechTotalMap R N (commonTwistDualSheafLeftZ R N F G φ)).f k).hom
        (s3bSerreDualTotalEquiv R N F hN k x))
  rw [commonTwistDualTotalEquiv_projection]
  have hm := congrArg (fun g => g.hom (s3bSerreDualTotalEquiv R N F hN k x))
    (serreCechTotalMap_projection R N (commonTwistDualSheafLeftZ R N F G φ) k p)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hm
  rw [hm, s3bSerreDualTotalEquiv_projection]
  by_cases hp : 0 ≤ k - (p : ℤ)
  · obtain ⟨m, hk⟩ : ∃ m : ℕ, k = (m : ℤ) + (p : ℤ) :=
      ⟨(k - (p : ℤ)).toNat, by omega⟩
    apply (commonTwistDualTotalSheafCechEquiv R N F G φ m p.val
      (k - (p : ℤ)) (by omega)).injective
    rw [commonTwistDualTotalSheafCechEquiv_toComponent R N F G φ hN m k p hk]
    change (s3bDualColumnSign N m : ℤ) •
        commonTwistDualTotalColumnActual R N F G φ hN m p.val k hk
          (((commonTwistDualCechLeft R N F G φ hN).f k).hom x) =
      commonTwistDualTotalSheafCechEquiv R N F G φ m p.val (k - (p : ℤ)) (by omega)
        (moduleCechLinearMap
          ((HomologicalComplex.extendMap (commonTwistDualSheafLeft R N F G φ)
            ComplexShape.embeddingUpNat).f (k - (p : ℤ))) p.val
          (s3bSerreDualToComponent R N F hN k p x))
    rw [commonTwistDualTotalSheafCechEquiv_map R N F G φ F
        (commonTwistDualSheafLeft R N F G φ) m p.val (k - (p : ℤ)) (by omega),
      s3bDualSheafCechEquiv_toComponent R N F hN m k p hk x, map_zsmul,
      commonTwistDualCechLeft_columnActual R N F G φ hN m p.val k hk]
    rfl
  · haveI := (ModuleCat.isZero_iff_subsingleton).mp
      (commonTwistDualTotalComponent_isZero R N F G φ k p (by omega))
    exact Subsingleton.elim _ _

/-- The actual Right dual sheaf total is the frozen Laurent comparison,
with its original normalization and no added scalar. -/
theorem commonTwistDualTotalRight_naturality :
    commonTwistDualCechRight R N F G φ hN ≫ (commonTwistDualTotalIso R N F G φ hN).hom =
      (s3bSerreDualTotalIso R N G hN).hom ≫
        serreCechTotalMap R N (commonTwistDualSheafRightZ R N F G φ) := by
  apply HomologicalComplex.hom_ext
  intro k
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply (serreCechTotalComponentsEquiv R N (commonTwistDualTotalExtended R N F G φ) k).injective
  funext p
  change (serreCechComponentProjection R N (commonTwistDualTotalExtended R N F G φ) k p).hom
      (commonTwistDualTotalEquiv R N F G φ hN k
        (((commonTwistDualCechRight R N F G φ hN).f k).hom x)) =
    (serreCechComponentProjection R N (commonTwistDualTotalExtended R N F G φ) k p).hom
      (((serreCechTotalMap R N (commonTwistDualSheafRightZ R N F G φ)).f k).hom
        (s3bSerreDualTotalEquiv R N G hN k x))
  rw [commonTwistDualTotalEquiv_projection]
  have hm := congrArg (fun g => g.hom (s3bSerreDualTotalEquiv R N G hN k x))
    (serreCechTotalMap_projection R N (commonTwistDualSheafRightZ R N F G φ) k p)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hm
  rw [hm, s3bSerreDualTotalEquiv_projection]
  by_cases hp : 0 ≤ k - (p : ℤ)
  · obtain ⟨m, hk⟩ : ∃ m : ℕ, k = (m : ℤ) + (p : ℤ) :=
      ⟨(k - (p : ℤ)).toNat, by omega⟩
    apply (commonTwistDualTotalSheafCechEquiv R N F G φ m p.val
      (k - (p : ℤ)) (by omega)).injective
    rw [commonTwistDualTotalSheafCechEquiv_toComponent R N F G φ hN m k p hk]
    change (s3bDualColumnSign N m : ℤ) •
        commonTwistDualTotalColumnActual R N F G φ hN m p.val k hk
          (((commonTwistDualCechRight R N F G φ hN).f k).hom x) =
      commonTwistDualTotalSheafCechEquiv R N F G φ m p.val (k - (p : ℤ)) (by omega)
        (moduleCechLinearMap
          ((HomologicalComplex.extendMap (commonTwistDualSheafRight R N F G φ)
            ComplexShape.embeddingUpNat).f (k - (p : ℤ))) p.val
          (s3bSerreDualToComponent R N G hN k p x))
    rw [commonTwistDualTotalSheafCechEquiv_map R N F G φ G
        (commonTwistDualSheafRight R N F G φ) m p.val (k - (p : ℤ)) (by omega),
      s3bDualSheafCechEquiv_toComponent R N G hN m k p hk x, map_zsmul,
      commonTwistDualCechRight_columnActual R N F G φ hN m p.val k hk]
    rfl
  · haveI := (ModuleCat.isZero_iff_subsingleton).mp
      (commonTwistDualTotalComponent_isZero R N F G φ k p (by omega))
    exact Subsingleton.elim _ _

end ArithCoh.SerreLambda
