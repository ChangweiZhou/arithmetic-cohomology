module

public import RequestProject.PNSerreDuality.S3BAffineProjectiveResolution
public import RequestProject.SerreLambda.AffineSectionBaseChange

/-! The actual all-column S3B section resolution commutes with scalar
extension through the adjoint of its original sheaf restriction maps. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite
open ArithCoh.Projective ArithCoh.TwistGeneration ArithCoh.SerreLambda
open scoped TensorProduct ChangeOfRings
namespace ArithCoh.PNSerre

variable (R : Type) [CommRing R] (N : ℕ) [IsNoetherianRing R]
  (F : (space R N).Modules) [F.IsFinitePresentation]
  {U V : (space R N).Opens} (h : V ≤ U)

/-- The original section restrictions linearize to a map of the actual
S3B complexes, retaining every resolution degree. -/
def s3bAffineSectionBaseChangeMap :
    (((ModuleCat.extendScalars ((space R N).presheaf.map (homOfLE h).op).hom).mapHomologicalComplex (.down ℕ)).obj (s3bAffineSectionComplex R N F U)) ⟶
        s3bAffineSectionComplex R N F V where
  f m := actualSectionBaseChange (resolutionTerm R N F m) h
  comm' m n hrel := by
    change actualSectionBaseChange (resolutionTerm R N F m) h ≫
        (s3bAffineSectionComplex R N F V).d m n =
      (ModuleCat.extendScalars ((space R N).presheaf.map (homOfLE h).op).hom).map
        ((s3bAffineSectionComplex R N F U).d m n) ≫
          actualSectionBaseChange (resolutionTerm R N F n) h
    by_cases hmn : m = n + 1
    · subst m
      rw [s3bAffineSectionComplex_d, s3bAffineSectionComplex_d]
      exact (actualSectionBaseChange_naturality (resolutionTerm R N F (n + 1)) h
        (s3bTwistDifferential R N F n)).symm
    · rw [(s3bAffineSectionComplex R N F V).shape m n (by simpa [eq_comm] using hmn),
        (s3bAffineSectionComplex R N F U).shape m n (by simpa [eq_comm] using hmn),
        CategoryTheory.Functor.map_zero]
      simp

/-- Every component is the independently defined tensor-section map. -/
theorem s3bAffineSectionBaseChangeMap_f (m : ℕ) :
    (s3bAffineSectionBaseChangeMap R N F h).f m =
      actualSectionBaseChange (resolutionTerm R N F m) h := rfl

/-- Tensor generators go to their original sheaf restrictions in every column. -/
theorem s3bAffineSectionBaseChangeMap_one_tmul (m : ℕ)
    (s : Γ(resolutionTerm R N F m, U)) :
    (s3bAffineSectionBaseChangeMap R N F h).f m
        ((1 : Γ(space R N, V)) ⊗ₜ[Γ(space R N, U),
          ((space R N).presheaf.map (homOfLE h).op).hom] s) =
      (resolutionTerm R N F m).presheaf.map (homOfLE h).op s :=
  actualSectionBaseChange_one_tmul (resolutionTerm R N F m) h s

/-- The actual zero-degree S3B presentation commutes with this same map. -/
theorem s3bAffineSectionBaseChangeMap_augmentation :
    (s3bAffineSectionBaseChangeMap R N F h).f 0 ≫
        (s3bAffineSectionAugmentation R N F V).f 0 =
      (ModuleCat.extendScalars ((space R N).presheaf.map (homOfLE h).op).hom).map
        ((s3bAffineSectionAugmentation R N F U).f 0) ≫
          actualSectionBaseChange F h := by
  rw [s3bAffineSectionBaseChangeMap_f, s3bAffineSectionAugmentation_f_zero,
    s3bAffineSectionAugmentation_f_zero]
  exact (actualSectionBaseChange_naturality (resolutionTerm R N F 0) h
    (resolutionπ R N F 0)).symm

end ArithCoh.PNSerre
