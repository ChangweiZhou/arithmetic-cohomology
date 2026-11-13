import RequestProject.Archimedean.ComplexProjectiveAmbientDifferentialBaseChange
import RequestProject.Archimedean.ComplexFibreAmbientDifferentialFrame

/-!
# Canonical ambient differential base change on an actual refined chart

The canonical Kähler base-change equivalence on the actual complex ambient
polynomial chart is extended first along the actual curve presentation and
then along the supplied affine-refinement ring map. Its definition uses only
extension of scalars. The original coordinate differentials and the actual
extended ambient basis agree under this map, in their original order.

The source retains all three tensor products. Identifying it with a direct
arithmetic-to-refinement tensor product additionally uses the corresponding
geometric scalar square; no such square or flattening is assumed here.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.Projective
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialTransport
open ArithCoh.Archimedean.ComplexProjectiveAmbientDifferentialBaseChange
open scoped TensorProduct

namespace ArithCoh.Archimedean.ComplexFibreAmbientDifferentialBaseChange

variable {K : Type} [Field K] [NumberField K]
variable (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1))

local instance originalSectionsAlgebra_ComplexFibreAmbientDifferentialBaseChange : Algebra (𝓞 K) (originalChartRing C i) :=
  (structureMap (𝓞 K) C.dimension).sectionsAlgebra
    (standardOpen (𝓞 K) C.dimension i)

local instance chartAlgebra : Algebra ℂ (chartRing C σ i) :=
  affineSectionAlgebra (complexFibreMap C σ) (complexFibreCurveChartOpen C σ i)

local instance presentationAlgebra :
    Algebra (polynomialChartRing C) (chartRing C σ i) :=
  (complexFibreCoordinatePolynomialExtension C σ i).algebra₂

variable {T : CommRingCat} (f : chartRing C σ i ⟶ T)

/-- The arithmetic chart differentials, with the actual polynomial-chart,
curve-chart, and refinement scalar extensions retained in order. -/
abbrev iteratedArithmeticAmbientModule : ModuleCat T := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C σ i
  letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
  exact ModuleCat.of T
    (T ⊗[chartRing C σ i]
      ((chartRing C σ i) ⊗[polynomialChartRing C]
        ((polynomialChartRing C) ⊗[originalChartRing C i]
          KaehlerDifferential (𝓞 K) (originalChartRing C i))))

/-- The genuine ambient differential comparison is the twice scalar-extended
canonical Kähler base-change equivalence. No basis defines this map. -/
def refinedAmbientDifferentialBaseChange :
    letI := complexFibreChartComplexAlgebra σ
    letI := originalPolynomialAlgebra C σ i
    letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
    iteratedArithmeticAmbientModule C σ i f ≃ₗ[T] extendedAmbientModule C σ i f := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C σ i
  letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
  let e := LinearEquiv.baseChange (polynomialChartRing C) (chartRing C σ i)
    ((polynomialChartRing C) ⊗[originalChartRing C i]
      KaehlerDifferential (𝓞 K) (originalChartRing C i))
    (KaehlerDifferential ℂ (polynomialChartRing C))
    (actualDifferentialBaseChange C σ i)
  exact LinearEquiv.baseChange (chartRing C σ i) T _ _ e

/-- The canonical map on every original universal differential, with all
three pure-tensor coefficients explicit. -/
theorem refinedAmbientDifferentialBaseChange_tmul_D
    (t : T) (s : chartRing C σ i) (q : polynomialChartRing C)
    (b : originalChartRing C i) :
    letI := complexFibreChartComplexAlgebra σ
    letI := originalPolynomialAlgebra C σ i
    letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
    refinedAmbientDifferentialBaseChange C σ i f
      (t ⊗ₜ[chartRing C σ i]
        (s ⊗ₜ[polynomialChartRing C]
          (q ⊗ₜ[originalChartRing C i]
            KaehlerDifferential.D (𝓞 K) (originalChartRing C i) b))) =
      t ⊗ₜ[chartRing C σ i]
        (s ⊗ₜ[polynomialChartRing C]
          (q • KaehlerDifferential.D ℂ (polynomialChartRing C)
            (originalToPolynomial C σ i b))) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C σ i
  letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
  change t ⊗ₜ[chartRing C σ i]
      (s ⊗ₜ[polynomialChartRing C]
        (actualDifferentialBaseChange C σ i
          (q ⊗ₜ[originalChartRing C i]
            KaehlerDifferential.D (𝓞 K) (originalChartRing C i) b))) = _
  rw [actualDifferentialBaseChange_tmul_D]

/-- The original arithmetic coordinate differential, with the three actual
scalar extensions. This is a tuple of universal differentials, not a chosen
module basis or a basis-defined comparison. -/
def refinedOriginalAmbientCoordinate (a : Fin C.dimension) :
    letI := complexFibreChartComplexAlgebra σ
    letI := originalPolynomialAlgebra C σ i
    letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
    iteratedArithmeticAmbientModule C σ i f := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C σ i
  letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
  exact (1 : T) ⊗ₜ[chartRing C σ i]
    ((1 : chartRing C σ i) ⊗ₜ[polynomialChartRing C]
      ((1 : polynomialChartRing C) ⊗ₜ[originalChartRing C i]
        KaehlerDifferential.D (𝓞 K) (originalChartRing C i)
          (coordinateSection (𝓞 K) C.dimension i (i.succAbove a))))

/-- Each literal original arithmetic coordinate differential maps to the
corresponding actual extended ambient basis vector. -/
theorem refinedAmbientDifferentialBaseChange_coordinate (a : Fin C.dimension) :
    letI := complexFibreChartComplexAlgebra σ
    letI := originalPolynomialAlgebra C σ i
    letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
    refinedAmbientDifferentialBaseChange C σ i f
      (refinedOriginalAmbientCoordinate C σ i f a) =
        extendedAmbientBasis C σ i f a := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C σ i
  letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
  rw [refinedOriginalAmbientCoordinate, refinedAmbientDifferentialBaseChange_tmul_D,
    originalToPolynomial_coordinate, one_smul]
  exact (extendedAmbientBasis_apply C σ i f a).symm

/-- The exterior-power map is induced by the canonical differential map. -/
def refinedAmbientTopDifferentialMap :
    letI := complexFibreChartComplexAlgebra σ
    letI := originalPolynomialAlgebra C σ i
    letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
    (⋀[T]^C.dimension (iteratedArithmeticAmbientModule C σ i f)) →ₗ[T]
      (⋀[T]^C.dimension (extendedAmbientModule C σ i f)) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C σ i
  letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
  exact exteriorPower.map C.dimension
    (refinedAmbientDifferentialBaseChange C σ i f).toLinearMap

/-- The ordered original differential wedge is sent to the ordered actual
polynomial ambient wedge, without a permutation or an additional scalar. -/
theorem refinedAmbientTopDifferentialMap_ordered :
    letI := complexFibreChartComplexAlgebra σ
    letI := originalPolynomialAlgebra C σ i
    letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
    refinedAmbientTopDifferentialMap C σ i f
      (exteriorPower.ιMulti T C.dimension
        (refinedOriginalAmbientCoordinate C σ i f)) =
      exteriorPower.ιMulti T C.dimension (extendedAmbientBasis C σ i f) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C σ i
  letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
  rw [refinedAmbientTopDifferentialMap, exteriorPower.map_apply_ιMulti]
  apply congrArg (exteriorPower.ιMulti T C.dimension)
  funext a
  exact refinedAmbientDifferentialBaseChange_coordinate C σ i f a

/-- The same induced map preserves the original projective sign. -/
theorem refinedAmbientTopDifferentialMap_signed :
    letI := complexFibreChartComplexAlgebra σ
    letI := originalPolynomialAlgebra C σ i
    letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
    refinedAmbientTopDifferentialMap C σ i f
      ((-1 : T) ^ i.val • exteriorPower.ιMulti T C.dimension
        (refinedOriginalAmbientCoordinate C σ i f)) =
      (-1 : T) ^ i.val • exteriorPower.ιMulti T C.dimension
        (extendedAmbientBasis C σ i f) := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C σ i
  letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
  rw [map_smul, refinedAmbientTopDifferentialMap_ordered]

/-- The signed original ordered tuple maps to precisely the generator used
by the checked actual ambient determinant frame. -/
theorem refinedAmbientTopDifferentialMap_signed_generator :
    letI := complexFibreChartComplexAlgebra σ
    letI := originalPolynomialAlgebra C σ i
    letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
    refinedAmbientTopDifferentialMap C σ i f
      ((-1 : T) ^ i.val • exteriorPower.ιMulti T C.dimension
        (refinedOriginalAmbientCoordinate C σ i f)) =
      (signedAmbientDeterminantFrame C σ i f).symm 1 := by
  letI := complexFibreChartComplexAlgebra σ
  letI := originalPolynomialAlgebra C σ i
  letI : Algebra (chartRing C σ i) T := f.hom.toAlgebra
  exact (refinedAmbientTopDifferentialMap_signed C σ i f).trans
    (signedAmbientDeterminantFrame_symm_one C σ i f).symm

end ArithCoh.Archimedean.ComplexFibreAmbientDifferentialBaseChange
