import RequestProject.Archimedean.ThetaFamily.OriginalDivisorGlobalTransitionEvaluation
import RequestProject.RelativeCanonical.GeometricComplexPointCoordinatesTransition

/-!
# Whole-open coordinates of the actual global divisor-family fibres

Every coordinate equivalence uses the genuine pair-point pullback of the
original self-product family. The canonical point lift is constructed on
its whole frame open. Its overlap law is the evaluated original section
coordinate, rather than a replacement scalar transition.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean.ThetaFamily
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local notation "Y" => oneGraphTotal (complexFibreMap C σ)

private theorem pairPoint_range (x q : ComplexRationalPoint C σ) (U : (Y).Opens)
    (h : originalDivisorPairPoint C σ x q default ∈ U) :
    Set.range (originalDivisorPairPoint C σ x q) ⊆ (U : Set Y) := by
  rintro _ ⟨z, rfl⟩
  simpa only [Subsingleton.elim z default] using h

private def pairPointLift (x q : ComplexRationalPoint C σ) (U : (Y).Opens)
    (h : originalDivisorPairPoint C σ x q default ∈ U) :
    Spec (CommRingCat.of ℂ) ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι (originalDivisorPairPoint C σ x q)
    (by simpa only [Scheme.Opens.range_ι] using pairPoint_range C σ x q U h)

private theorem pairPointLift_fac (x q : ComplexRationalPoint C σ) (U : (Y).Opens)
    (h : originalDivisorPairPoint C σ x q default ∈ U) :
    pairPointLift C σ x q U h ≫ U.ι = originalDivisorPairPoint C σ x q :=
  IsOpenImmersion.lift_fac _ _ _

/-- Coordinates in an actual whole-open section frame on the original
pair-point fibre. The point factorization is constructed from membership. -/
def originalGlobalDivisorFrameCoordinates (p : ComplexRationalPoint C σ)
    (U : (Y).Opens) (s : Γ(originalDivisorGlobalFamily C σ p, U))
    (hs : Scheme.Modules.IsFrameOn s U) (x q : ComplexRationalPoint C σ)
    (hx : originalDivisorPairPoint C σ x q default ∈ U) :
    originalDivisorFamilyFibre C σ p x q ≃ₗ[ℂ] ℂ :=
  geometricComplexPointFibreCoordinates (originalDivisorGlobalFamily C σ p)
    (originalDivisorPairPoint C σ x q) U (pairPointLift C σ x q U hx)
    (pairPointLift_fac C σ x q U hx) (sectionFrameRestrictionUnitIso _ U s hs)

namespace ChosenChartProduct
variable (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)
local notation "T" => tensorScheme C σ hSmooth p
local notation "I" => Scheme.IdealSheafData.toModules
  (Scheme.Hom.ker (tensorDiagonal C σ hSmooth p))
local notation "N" => originalDivisorGlobalFamily C σ p

/-- The original whole-open inner and outer coordinates have exactly the
same evaluated transition already obtained from the actual ideal inclusions. -/
theorem originalGlobalDivisorFrameCoordinates_change
    (W : (T).Opens) (τ : Γ(I, W)) (hτ : Scheme.Modules.IsFrameOn τ W)
    (x q : ComplexRationalPoint C σ)
    (hxU : originalDivisorPairPoint C σ x q default ∈
      originalGlobalDivisorInnerOpen C σ hSmooth p W)
    (hxO : originalDivisorPairPoint C σ x q default ∈
      originalGlobalDivisorOuterOpen C σ p)
    (Q : Spec (CommRingCat.of ℂ) ⟶
      (originalGlobalDivisorInnerOpen C σ hSmooth p W ⊓
        originalGlobalDivisorOuterOpen C σ p).toScheme)
    (hQ : Q ≫ (originalGlobalDivisorInnerOpen C σ hSmooth p W ⊓
        originalGlobalDivisorOuterOpen C σ p).ι = originalDivisorPairPoint C σ x q)
    (v : originalDivisorFamilyFibre C σ p x q) :
    originalGlobalDivisorFrameCoordinates C σ p
        (originalGlobalDivisorInnerOpen C σ hSmooth p W)
        (originalGlobalDivisorInnerFrame C σ hSmooth p W τ hτ)
        (originalGlobalDivisorInnerFrame_isFrame C σ hSmooth p W τ hτ) x q hxU v =
      originalGlobalDivisorTransitionValue C σ hSmooth p W τ hτ Q *
        originalGlobalDivisorFrameCoordinates C σ p
          (originalGlobalDivisorOuterOpen C σ p)
          (originalGlobalDivisorOuterSection C σ p)
          (originalGlobalDivisorOuterSection_isFrame C σ p hSmooth) x q hxO v := by
  let U := originalGlobalDivisorInnerOpen C σ hSmooth p W
  let O := originalGlobalDivisorOuterOpen C σ p
  let V : (Y).Opens := U ⊓ O
  let s := originalGlobalDivisorInnerFrame C σ hSmooth p W τ hτ
  let t := originalGlobalDivisorOuterSection C σ p
  have hs := originalGlobalDivisorInnerFrame_isFrame C σ hSmooth p W τ hτ
  have ht := originalGlobalDivisorOuterSection_isFrame C σ p hSmooth
  have hk : (N).presheaf.map (homOfLE (show V ≤ O from inf_le_right)).op t =
      originalGlobalDivisorCoordinate C σ hSmooth p W τ hτ •
        (N).presheaf.map (homOfLE (show V ≤ U from inf_le_left)).op s :=
    ((Scheme.Modules.frameSectionsEquiv s hs
      (Over.mk (homOfLE (show V ≤ U from inf_le_left)))).apply_symm_apply
      ((N).presheaf.map (homOfLE (show V ≤ O from inf_le_right)).op t)).symm
  have hp : Set.range (originalDivisorPairPoint C σ x q) ⊆ (V : Set Y) := by
    rintro _ ⟨z, rfl⟩
    rw [← hQ, Scheme.Hom.comp_apply]
    exact (Q z).property
  exact geometricComplexPointFibreCoordinates_transition N
    (originalDivisorPairPoint C σ x q) U O V inf_le_left inf_le_right
    (pairPointLift C σ x q U hxU) (pairPointLift_fac C σ x q U hxU)
    (pairPointLift C σ x q O hxO) (pairPointLift_fac C σ x q O hxO)
    Q hQ hp s hs t ht (originalGlobalDivisorCoordinate C σ hSmooth p W τ hτ) hk v

end ChosenChartProduct
end ArithCoh.Archimedean.ThetaFamily
