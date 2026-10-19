import RequestProject.Archimedean.ComplexPointInsertion.DistinctPointKernelSwap
import RequestProject.TwistGeneration.KernelLinearSequencesCore
import RequestProject.FiniteHermitian.DeterminantMap

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ArithCoh.Curves ArithCoh.SheafCoh ArithCoh.TwistGeneration ArithCoh.FiniteHermitian
namespace ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology

variable {X : Scheme.{0}}
  [HasExt.{0} (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})]
  (φ : ℂ →+* Γ(X, ⊤))

lemma map_comp {A B D : X.Modules} (f : A ⟶ B) (g : B ⟶ D) (j : ℕ) :
    cohomologyLinearMap φ (f ≫ g) j =
      (cohomologyLinearMap φ g j).comp (cohomologyLinearMap φ f j) := by
  ext x
  change H'map ((moduleSheafToAb X).map (f ≫ g)) j ⊤ x =
    H'map ((moduleSheafToAb X).map g) j ⊤
      (H'map ((moduleSheafToAb X).map f) j ⊤ x)
  rw [Functor.map_comp, H'map_comp]

lemma map_id (A : X.Modules) (j : ℕ) :
    cohomologyLinearMap φ (𝟙 A) j = LinearMap.id := by
  ext x
  change H'map ((moduleSheafToAb X).map (𝟙 A)) j ⊤ x = x
  rw [CategoryTheory.Functor.map_id, H'map_id]

/-- The actual cohomology map of an original module-sheaf isomorphism. -/
def cohomologyEquiv {A B : X.Modules} (s : A ≅ B) (j : ℕ) :
    HR φ A j ≃ₗ[ℂ] HR φ B j := by
  refine LinearEquiv.ofLinear (cohomologyLinearMap φ s.hom j)
    (cohomologyLinearMap φ s.inv j) ?_ ?_
  · rw [← map_comp, s.inv_hom_id, map_id]
  · rw [← map_comp, s.hom_inv_id, map_id]

abbrev cohomologyLine (A : X.Modules) :=
  DetLine (Module.finrank ℂ (HR φ A 0)) (Module.finrank ℂ (HR φ A 1))
    (HR φ A 0) (HR φ A 1)

/-- Exterior/dual transport induced by the actual degree-zero and degree-one
cohomology maps. No determinant-line coordinate is chosen. -/
def determinantEquiv {A B : X.Modules} (s : A ≅ B) :
    cohomologyLine φ A ≃ₗ[ℂ] cohomologyLine φ B := by
  have h0 := (cohomologyEquiv φ s 0).finrank_eq
  have h1 := (cohomologyEquiv φ s 1).finrank_eq
  unfold cohomologyLine
  rw [← h0, ← h1]
  exact detLineMap (cohomologyEquiv φ s 0) (cohomologyEquiv φ s 1)

open ArithCoh.DRR.Divisor
variable (f : X ⟶ Spec (CommRingCat.of ℂ))
  (p q : Spec (CommRingCat.of ℂ) ⟶ X)
  (hp : p ≫ f = 𝟙 _) (hq : q ≫ f = 𝟙 _) (hne : p ≠ q) (N : X.Modules)

abbrev swapCohomology (j : ℕ) :=
  cohomologyEquiv φ (DistinctPointKernelSwap.swap f p q hp hq hne N) j

abbrev swapDeterminant :=
  determinantEquiv φ (DistinctPointKernelSwap.swap f p q hp hq hne N)

/-- The original inclusion triangle holds on every actual cohomology group. -/
theorem swapCohomology_inclusion (j : ℕ) :
    (cohomologyLinearMap φ ((insertionSequence q (twistDown p N)).f ≫
      (insertionSequence p N).f) j).comp
        (swapCohomology φ f p q hp hq hne N j).toLinearMap =
    cohomologyLinearMap φ ((insertionSequence p (twistDown q N)).f ≫
      (insertionSequence q N).f) j := by
  change (cohomologyLinearMap φ _ j).comp (cohomologyLinearMap φ _ j) = _
  rw [← map_comp, DistinctPointKernelSwap.swap_hom_inclusion]

end ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
