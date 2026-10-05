module

public import RequestProject.SerreLambda.CommonTwistTotalAugmentation
public import RequestProject.SerreLambda.CommonTwistTotalKProjective

/-! The actual common total comparisons and their genuine augmentation
triangle. The right comparison is a quasi-isomorphism only over an actual
isomorphism of the original sheaves. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits HomologicalComplex
open ArithCoh.Projective ArithCoh.PNCoh ArithCoh.Curves ArithCoh.SheafCoh
  ArithCoh.TwistGeneration ArithCoh.Laurent ArithCoh.PNSerre

namespace ArithCoh.SerreLambda
variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F G : (space R N).Modules) [F.IsFinitePresentation] [G.IsFinitePresentation]
  (f : F ⟶ G) (hN : 0 < N)

/-- The original integer-graded Cech map has the original coefficient map
in every retained nonnegative degree. -/
theorem commonTwistTotalResolvedMap_coordinates (q : ℕ)
    (x : (sheafCechComplexZ (baseAction (pnBase R N) F) (pnSys R N)).X (q : ℤ)) :
    s3bResolvedCoordinates R N G q q rfl
      ((((serreSheafCechFunctorZ R N).map f).f q).hom x) =
      moduleCechLinearMap f q (s3bResolvedCoordinates R N F q q rfl x) := by
  have h := SerreCechTotalCoordinates.extendMap_f_hom
    ((serreSheafCechFunctor R N).map f) q
  exact congrArg (fun g => g.hom x) h

/-- The right comparison's augmentation triangle is literal on all integer
degrees, with the original source morphism rather than a class-level map. -/
theorem commonTwistCechRight_augmentation_triangle :
    commonTwistCechRight R N F G f hN ≫ s3bAugmentation R N G hN =
      commonTwistAugmentationCech R N F G f hN ≫ (serreSheafCechFunctorZ R N).map f := by
  apply HomologicalComplex.hom_ext
  intro k
  by_cases hk : k < 0 ∨ (N : ℤ) < k
  · exact (s3bResolvedCech_isZero R N G k hk).eq_of_tgt _ _
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, k = (q : ℤ) := ⟨k.toNat, by omega⟩
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply (s3bResolvedCoordinates R N G q q rfl).injective
    change s3bResolvedCoordinates R N G q q rfl
      (((s3bAugmentation R N G hN).f q).hom
        (((commonTwistCechRight R N F G f hN).f q).hom x)) =
      s3bResolvedCoordinates R N G q q rfl
        ((((serreSheafCechFunctorZ R N).map f).f q).hom
          (((commonTwistAugmentationCech R N F G f hN).f q).hom x))
    rw [s3bAugmentation_f_coordinates,
      commonTwistTotalResolvedMap_coordinates,
      commonTwistAugmentationCech_coordinates]
    exact commonTwistCechRight_augmentation R N F G f hN q x

/-- The actual right Laurent total map is a quasi-isomorphism over an iso f. -/
theorem commonTwistCechRight_quasiIso [IsIso f] :
    QuasiIso (commonTwistCechRight R N F G f hN) := by
  haveI := s3bAugmentation_quasiIso R N G hN
  haveI := commonTwistAugmentationCech_quasiIso R N F G f hN
  haveI : QuasiIso (commonTwistCechRight R N F G f hN ≫ s3bAugmentation R N G hN) := by
    rw [commonTwistCechRight_augmentation_triangle]
    infer_instance
  exact quasiIso_of_comp_right (commonTwistCechRight R N F G f hN) (s3bAugmentation R N G hN)

end ArithCoh.SerreLambda
