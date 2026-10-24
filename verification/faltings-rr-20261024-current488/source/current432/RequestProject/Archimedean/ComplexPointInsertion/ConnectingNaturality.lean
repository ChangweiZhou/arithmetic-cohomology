import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapCohomology
import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapTotalSequence
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointTwoInsertionSetup

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.TwistGeneration
namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapConnecting

variable {X : Scheme.{0}}
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
  (φ : ℂ →+* Γ(X, ⊤))

/-- Naturality of the original connecting linear map, using the already-proved
naturality of the original extension class. -/
theorem connecting_natural {S S' : ShortComplex X.Modules}
    (hS : S.ShortExact) (hS' : S'.ShortExact) (ψ : S ⟶ S') :
    (cohomologyLinearMap φ ψ.τ₁ 1).comp (PointPair.seqδ φ S hS) =
      (PointPair.seqδ φ S' hS').comp (cohomologyLinearMap φ ψ.τ₃ 0) := by
  ext x
  change (x.comp (hS.map_of_exact (moduleSheafToAb X)).extClass rfl).comp
      (Abelian.Ext.mk₀ ((moduleSheafToAb X).map ψ.τ₁)) (add_zero 1) =
    (x.comp (Abelian.Ext.mk₀ ((moduleSheafToAb X).map ψ.τ₃)) (add_zero 0)).comp
      (hS'.map_of_exact (moduleSheafToAb X)).extClass rfl
  exact OriginalCokernel.mapped_extConnecting_natural (moduleSheafToAb X) hS hS' ψ x

end ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapConnecting
