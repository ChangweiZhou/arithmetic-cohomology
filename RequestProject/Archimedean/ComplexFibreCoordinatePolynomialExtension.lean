import RequestProject.Archimedean.ComplexFibreChartSections
import RequestProject.Archimedean.ProjectiveCoordinateComplementGeneration
import RequestProject.Archimedean.ProjectiveSectionGeneration
import Mathlib.RingTheory.Extension.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-! An actual polynomial presentation of each original complex-fibre projective
chart over its genuine complex scalar map, with exactly the complementary
projective coordinates as variables. The kernel is the actual evaluation
kernel; comparison with the original conormal sheaf remains separate. -/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Projective
namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)

local instance coordinatePolynomialSectionAlgebra (i : Fin (C.dimension + 1)) :
    Algebra ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

 theorem complexFibreCurveCoordinateSection_self (i : Fin (C.dimension + 1)) :
    complexFibreCurveCoordinateSection C σ i i = 1 := by
  have hself : coordinateSection (𝓞 K) C.dimension i i = 1 := by
    apply (basicSectionRingEquiv (𝓞 K) C.dimension (MvPolynomial.X i)
      (coordinate_mem (𝓞 K) C.dimension i) one_pos).injective
    rw [basicSectionRingEquiv_coordinateSection, coordinateFraction_self, map_one]
  change (complexFibreι C σ).app (C.curveStandardOpen i)
    (C.embedding.app (standardOpen (𝓞 K) C.dimension i)
      (coordinateSection (𝓞 K) C.dimension i i)) = 1
  rw [hself, map_one, map_one]

 theorem complexFibreComplementaryCoordinates_adjoin_top (i : Fin (C.dimension + 1)) :
    Algebra.adjoin ℂ (Set.range (fun a : Fin C.dimension =>
      complexFibreCurveCoordinateSection C σ i (i.succAbove a))) = ⊤ := by
  classical
  apply top_unique
  rw [← complexFibreCurveCoordinateSection_adjoin_top C σ i, Algebra.adjoin_le_iff]
  rintro _ ⟨j, rfl⟩
  by_cases h : j = i
  · subst j
    rw [complexFibreCurveCoordinateSection_self]
    exact one_mem _
  · let a := (finSuccAboveEquiv i).symm ⟨j, h⟩
    have ha : i.succAbove a = j :=
      congrArg Subtype.val ((finSuccAboveEquiv i).apply_symm_apply ⟨j, h⟩)
    exact Algebra.subset_adjoin ⟨a, congrArg (complexFibreCurveCoordinateSection C σ i) ha⟩

 def complexFibreCoordinatePolynomialMap (i : Fin (C.dimension + 1)) :
    MvPolynomial (Fin C.dimension) ℂ →ₐ[ℂ]
      Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  MvPolynomial.aeval (fun a => complexFibreCurveCoordinateSection C σ i (i.succAbove a))

 theorem complexFibreCoordinatePolynomialMap_surjective (i : Fin (C.dimension + 1)) :
    Function.Surjective (complexFibreCoordinatePolynomialMap C σ i) := by
  apply (AlgHom.range_eq_top _).mp
  exact (Algebra.adjoin_range_eq_range_aeval ℂ _).symm.trans
    (complexFibreComplementaryCoordinates_adjoin_top C σ i)

 def complexFibreCoordinatePolynomialExtension (i : Fin (C.dimension + 1)) :
    Algebra.Extension ℂ Γ(complexFibre C σ, complexFibreCurveChartOpen C σ i) :=
  Algebra.Extension.ofSurjective (complexFibreCoordinatePolynomialMap C σ i)
    (complexFibreCoordinatePolynomialMap_surjective C σ i)

 theorem complexFibreCoordinatePolynomialMap_variable
    (i : Fin (C.dimension + 1)) (a : Fin C.dimension) :
    complexFibreCoordinatePolynomialMap C σ i (MvPolynomial.X a) =
      complexFibreCurveCoordinateSection C σ i (i.succAbove a) := by
  exact MvPolynomial.aeval_X _ _

end ArithCoh.Archimedean
