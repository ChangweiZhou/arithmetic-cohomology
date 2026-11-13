import RequestProject.Archimedean.ThetaFamily.OriginalPointDivisorTransitionEvaluationFramed
import RequestProject.RelativeCanonical.GeometricComplexPointCoordinatesTransition

/-!
# Whole-open coordinates of the original point-divisor fibres

The analytic comparison's second carrier is independently the genuine point
pullback of dual(I_q) tensor I_p. Its whole-open coordinates come from the
original point-divisor frames. The transition below is the evaluated original
section coordinate already computed by the logarithmic presentation.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical
namespace ArithCoh.Archimedean.ThetaFamily
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local notation "X" => complexFibre C σ

/-- Coordinates of an independently defined original divisor fibre, from
its original whole-open frame and the constructed original point lift. -/
def originalPointDivisorFrameCoordinates (p q : ComplexRationalPoint C σ)
    (U : (X).Opens) (s : Γ(originalPointDivisorLine C σ p q, U))
    (hs : Scheme.Modules.IsFrameOn s U) (x : ComplexRationalPoint C σ)
    (hx : x.val default ∈ U) :
    GeometricComplexPointFibre (originalPointDivisorLine C σ p q) x.val ≃ₗ[ℂ] ℂ :=
  geometricComplexPointFibreCoordinates (originalPointDivisorLine C σ p q) x.val U
    (complexRationalPointLift C σ U x hx).val
    (congrArg Subtype.val (complexRationalPointLift_inclusion C σ U x hx))
    (sectionFrameRestrictionUnitIso _ U s hs)

namespace ChosenChartProduct
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local notation "d" => complexFibreChosenChart C σ hSmooth p
local notation "T" => tensorScheme C σ hSmooth p
local notation "I" => Scheme.IdealSheafData.toModules
  (Scheme.Hom.ker (tensorDiagonal C σ hSmooth p))

/-- The actual whole-open coordinates have the evaluated original
point-divisor transition, on the same original overlap point. -/
theorem originalPointDivisorFrameCoordinates_change
    (a : ℂ) (ha : a ∈ (d).chart.target) (h0 : 0 ∈ (d).chart.target)
    (W : (T).Opens) (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W)
    (x : ComplexRationalPoint C σ)
    (hxU : x.val default ∈ pointIdealCommonFrameOpen C σ hSmooth p a W)
    (hxO : x.val default ∈
      originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a))
    (Q : ComplexFibreAffinePoint C σ
      (pointIdealCommonFrameOpen C σ hSmooth p a W ⊓
        originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)))
    (hQ : Q.val ≫ (pointIdealCommonFrameOpen C σ hSmooth p a W ⊓
        originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a)).ι = x.val)
    (v : GeometricComplexPointFibre
      (originalPointDivisorLine C σ p (originalChartPoint C σ hSmooth p a)) x.val) :
    originalPointDivisorFrameCoordinates C σ p (originalChartPoint C σ hSmooth p a)
        (pointIdealCommonFrameOpen C σ hSmooth p a W)
        (originalPointDivisorInnerSection C σ p (originalChartPoint C σ hSmooth p a)
          (originalPointCommonFrame C σ hSmooth p a ha W τ hτ)
          (originalFixedCommonFrame C σ hSmooth p a h0 W τ hτ)
          (originalPointCommonFrame_isFrame C σ hSmooth p a ha W τ hτ))
        (originalPointDivisorInnerSection_isFrame C σ hSmooth p
          (originalChartPoint C σ hSmooth p a) _ _
          (originalPointCommonFrame_isFrame C σ hSmooth p a ha W τ hτ)
          (originalFixedCommonFrame_isFrame C σ hSmooth p a h0 W τ hτ)) x hxU v =
      originalPointDivisorTransitionValue C σ hSmooth p a ha h0 W τ hτ Q *
        originalPointDivisorFrameCoordinates C σ p (originalChartPoint C σ hSmooth p a)
          (originalPointDivisorOuterOpen C σ p (originalChartPoint C σ hSmooth p a))
          (originalPointDivisorOuterSection C σ p (originalChartPoint C σ hSmooth p a))
          (originalPointDivisorOuterSection_isFrame C σ hSmooth p
            (originalChartPoint C σ hSmooth p a)) x hxO v := by
  let q := originalChartPoint C σ hSmooth p a
  let N := originalPointDivisorLine C σ p q
  let U := pointIdealCommonFrameOpen C σ hSmooth p a W
  let O := originalPointDivisorOuterOpen C σ p q
  let V : (X).Opens := U ⊓ O
  let s := originalPointDivisorInnerSection C σ p q
    (originalPointCommonFrame C σ hSmooth p a ha W τ hτ)
    (originalFixedCommonFrame C σ hSmooth p a h0 W τ hτ)
    (originalPointCommonFrame_isFrame C σ hSmooth p a ha W τ hτ)
  let t := originalPointDivisorOuterSection C σ p q
  have hs := originalPointDivisorInnerSection_isFrame C σ hSmooth p q _ _
    (originalPointCommonFrame_isFrame C σ hSmooth p a ha W τ hτ)
    (originalFixedCommonFrame_isFrame C σ hSmooth p a h0 W τ hτ)
  have ht := originalPointDivisorOuterSection_isFrame C σ hSmooth p q
  let k := originalPointDivisorInnerCoordinate C σ hSmooth p q
    (originalPointCommonFrame C σ hSmooth p a ha W τ hτ)
    (originalFixedCommonFrame C σ hSmooth p a h0 W τ hτ)
    (originalPointCommonFrame_isFrame C σ hSmooth p a ha W τ hτ)
    (originalFixedCommonFrame_isFrame C σ hSmooth p a h0 W τ hτ)
  have hk : N.presheaf.map (homOfLE (show V ≤ O from inf_le_right)).op t =
      k • N.presheaf.map (homOfLE (show V ≤ U from inf_le_left)).op s :=
    ((Scheme.Modules.frameSectionsEquiv s hs
      (Over.mk (homOfLE (show V ≤ U from inf_le_left)))).apply_symm_apply
      (N.presheaf.map (homOfLE (show V ≤ O from inf_le_right)).op t)).symm
  have hp : Set.range x.val ⊆ (V : Set X) := by
    rintro _ ⟨z, rfl⟩
    rw [← hQ, Scheme.Hom.comp_apply]
    exact (Q.val z).property
  exact geometricComplexPointFibreCoordinates_transition N x.val U O V
    inf_le_left inf_le_right
    (complexRationalPointLift C σ U x hxU).val
    (congrArg Subtype.val (complexRationalPointLift_inclusion C σ U x hxU))
    (complexRationalPointLift C σ O x hxO).val
    (congrArg Subtype.val (complexRationalPointLift_inclusion C σ O x hxO))
    Q.val hQ hp s hs t ht k hk v

end ChosenChartProduct
end ArithCoh.Archimedean.ThetaFamily
