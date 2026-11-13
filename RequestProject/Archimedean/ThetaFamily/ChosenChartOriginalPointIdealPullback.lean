import RequestProject.Archimedean.ThetaFamily.ChosenChartDiagonalIdealPullback
import RequestProject.Archimedean.ThetaFamily.ChosenChartOriginalPointIdeal

/-!
# The pulled diagonal ideal and the original global complex-fibre point ideal

For a parameter in the actual chosen-chart target, compose the actual
diagonal-slice ideal comparison with the inverse of the actual global-point
chart comparison. The global point and its ideal remain on `complexFibre C σ`.
The inclusion triangle retains both the actual pullback unit and the actual
open-restriction unit. No frame or additional comparison is supplied.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local notation "d" => complexFibreChosenChart C σ hSmooth p

/-- The actual diagonal ideal pulled along the actual point slice is the
original global complex-fibre point ideal restricted along `fromSpec`. -/
def diagonalSliceOriginalPointIdealIso (a : ℂ) (_ha : a ∈ (d).chart.target) :
    (Scheme.Modules.pullback (diagonalSliceSpec C σ hSmooth p a)).obj
        ((tensorDiagonal C σ hSmooth p).ker.toModules) ≅
      ((originalChartPoint C σ hSmooth p a).val.ker.toModules).restrict
        (d).isAffineOpen.fromSpec :=
  diagonalSliceIdealPullbackIso C σ hSmooth p a ≪≫
    (originalPointIdealChartIso C σ hSmooth p a).symm

/-- The composite preserves the literal original inclusions, using the
actual restriction and pullback unit maps on the chosen affine Spec. -/
theorem diagonalSliceOriginalPointIdealIso_inclusion
    (a : ℂ) (ha : a ∈ (d).chart.target) :
    (diagonalSliceOriginalPointIdealIso C σ hSmooth p a ha).hom ≫
        (Scheme.Modules.restrictFunctor (d).isAffineOpen.fromSpec).map
          (originalChartPoint C σ hSmooth p a).val.ker.toModulesι ≫
        (Scheme.Modules.restrictUnitIso (d).isAffineOpen.fromSpec).hom =
      (Scheme.Modules.pullback (diagonalSliceSpec C σ hSmooth p a)).map
          ((tensorDiagonal C σ hSmooth p).ker.toModulesι) ≫
        (pullbackUnitIso (diagonalSliceSpec C σ hSmooth p a)).hom := by
  simp only [diagonalSliceOriginalPointIdealIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc]
  rw [← originalPointIdealChartIso_inclusion, Iso.inv_hom_id_assoc,
    diagonalSliceIdealPullbackIso_inclusion]

end ArithCoh.Archimedean.ThetaFamily.ChosenChartProduct
