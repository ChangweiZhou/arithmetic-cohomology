import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalSlice
import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalCartier

/-!
# Actual chosen-chart slice and evaluation scheme maps

The maps and their derived closed-immersion statements use the original
chosen-chart section algebra from the actual complex-fibre structure map.
They are independent of the scalar-extension kernel comparison and its
sheaf receiver.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves
open scoped TensorProduct

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "A" => SectionRing C σ hSmooth p
attribute [local instance] sliceSectionAlgebra

/-- The literal scheme slice fixing the second factor at the chosen-chart
point, using the original diagonal-slice algebra homomorphism. -/
def diagonalSliceSpec (a : ℂ) :
    affineScheme C σ hSmooth p ⟶ tensorScheme C σ hSmooth p :=
  Spec.map (CommRingCat.ofHom (diagonalSlice C σ hSmooth p a).toRingHom)

/-- The actual affine scheme point of the original chosen-chart evaluation. -/
def evaluationSpec (a : ℂ) :
    Spec (CommRingCat.of ℂ) ⟶ affineScheme C σ hSmooth p :=
  Spec.map (CommRingCat.ofHom (evaluation C σ hSmooth p a).toRingHom)

/-- Multiplication is surjective by the literal first tensor inclusion. -/
theorem tensorMultiplication_surjective :
    Function.Surjective (Algebra.TensorProduct.lmul' ℂ (S := A)) := by
  intro x
  refine ⟨x ⊗ₜ[ℂ] (1 : A), ?_⟩
  simp only [Algebra.TensorProduct.lmul'_apply_tmul, mul_one]

/-- The actual affine diagonal is a closed immersion, derived from
surjectivity rather than supplied as an extra premise. -/
theorem tensorDiagonal_isClosedImmersion :
    IsClosedImmersion (tensorDiagonal C σ hSmooth p) := by
  exact IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (Algebra.TensorProduct.lmul' ℂ (S := A)).toRingHom)
    (tensorMultiplication_surjective C σ hSmooth p)

/-- Every complex number is the value of its original geometric constant
section. No replacement scalar action is used. -/
theorem evaluation_surjective (a : ℂ) :
    Function.Surjective (evaluation C σ hSmooth p a) := by
  intro c
  refine ⟨algebraMap ℂ A c, ?_⟩
  simpa only [Algebra.algebraMap_self, RingHom.id_apply] using
    (evaluation C σ hSmooth p a).commutes c

/-- The original evaluation scheme point is a closed immersion. -/
theorem evaluationSpec_isClosedImmersion (a : ℂ) :
    IsClosedImmersion (evaluationSpec C σ hSmooth p a) := by
  exact IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (evaluation C σ hSmooth p a).toRingHom)
    (evaluation_surjective C σ hSmooth p a)

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
