import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalSliceKernel
import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalSliceMaps
import RequestProject.Archimedean.ThetaFamily.OriginalSpecIdealPullbackComparison

/-!
# The actual diagonal ideal on the actual chosen-chart point slice

The scalar structure on the chosen section ring is the original one from
the complex-fibre structure map. The multiplication, slice, and evaluation
maps are the previously constructed maps with this same scalar origin.

The algebraic slice-kernel isomorphism and its proved normalization are
inserted into the actual-Spec sheaf receiver. The result identifies the
pulled-back original diagonal ideal with the original evaluation-point
ideal, preserving the literal ideal inclusions and actual pullback unit.
No ideal isomorphism or normalization is supplied by the consumer.

The further restriction comparison with the global curve-point ideal is a
separate statement; it is not asserted here.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "A" => SectionRing C σ hSmooth p
attribute [local instance] sliceKernelSectionAlgebra
local notation "T" => A ⊗[ℂ] A

/-- The actual diagonal ideal pulled to the actual chosen-chart slice is
the actual evaluation-point ideal. The algebraic comparison is constructed
in `diagonalSliceIdealIso`, not provided by the caller. -/
def diagonalSliceIdealPullbackIso (a : ℂ) :
    (Scheme.Modules.pullback (diagonalSliceSpec C σ hSmooth p a)).obj
        ((tensorDiagonal C σ hSmooth p).ker.toModules) ≅
      (evaluationSpec C σ hSmooth p a).ker.toModules := by
  haveI : IsClosedImmersion (Spec.map
      (CommRingCat.ofHom (Algebra.TensorProduct.lmul' ℂ (S := A)).toRingHom)) :=
    tensorDiagonal_isClosedImmersion C σ hSmooth p
  haveI : IsClosedImmersion (Spec.map
      (CommRingCat.ofHom (evaluation C σ hSmooth p a).toRingHom)) :=
    evaluationSpec_isClosedImmersion C σ hSmooth p a
  exact originalSpecClosedIdealPullbackIso
    (CommRingCat.ofHom (Algebra.TensorProduct.lmul' ℂ (S := A)).toRingHom)
    (CommRingCat.ofHom (diagonalSlice C σ hSmooth p a).toRingHom)
    (CommRingCat.ofHom (evaluation C σ hSmooth p a).toRingHom)
    (diagonalSliceIdealIso C σ hSmooth p a)

/-- The point-slice comparison preserves the original ideal inclusions
through the actual pullback unit. There is no normalization premise. -/
theorem diagonalSliceIdealPullbackIso_inclusion (a : ℂ) :
    (diagonalSliceIdealPullbackIso C σ hSmooth p a).hom ≫
      (evaluationSpec C σ hSmooth p a).ker.toModulesι =
    (Scheme.Modules.pullback (diagonalSliceSpec C σ hSmooth p a)).map
        ((tensorDiagonal C σ hSmooth p).ker.toModulesι) ≫
      (pullbackUnitIso (diagonalSliceSpec C σ hSmooth p a)).hom := by
  haveI : IsClosedImmersion (Spec.map
      (CommRingCat.ofHom (Algebra.TensorProduct.lmul' ℂ (S := A)).toRingHom)) :=
    tensorDiagonal_isClosedImmersion C σ hSmooth p
  haveI : IsClosedImmersion (Spec.map
      (CommRingCat.ofHom (evaluation C σ hSmooth p a).toRingHom)) :=
    evaluationSpec_isClosedImmersion C σ hSmooth p a
  exact originalSpecClosedIdealPullbackIso_inclusion
    (CommRingCat.ofHom (Algebra.TensorProduct.lmul' ℂ (S := A)).toRingHom)
    (CommRingCat.ofHom (diagonalSlice C σ hSmooth p a).toRingHom)
    (CommRingCat.ofHom (evaluation C σ hSmooth p a).toRingHom)
    (diagonalSliceIdealIso C σ hSmooth p a)
    (diagonalSliceIdealIso_one_tmul C σ hSmooth p a)

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
