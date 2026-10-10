module

public import RequestProject.Mumford.ProductDoubleFreeCoordinates
public import RequestProject.Mumford.DoubleCechFreeDifferential

/-! Original free-Yoneda coefficients commute with both original rectangle differentials. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.CechSys ArithCoh.PNSerre
open ArithCoh.Curves ArithCoh.SerreLambda

namespace ArithCoh.Mumford.ProductDoubleFreeDifferential

open ExternalTensorSections DoubleCechExtAcyclic DoubleCechFreeResolution
open ProductDoubleFreeCoordinates

variable {R : Type} [CommRing R] {P X Y : Scheme.{0}}
  (f : X ⟶ Spec (.of R)) (a : P ⟶ X) (b : P ⟶ Y)
  (F : X.Modules) (G : Y.Modules)
  (UX : FiniteAffineCover X) (UY : FiniteAffineCover Y)
  [LinearOrder UX.ι] [LinearOrder UY.ι] [Fintype UX.ι] [Fintype UY.ι]

@[simp] theorem rectangleFreeToCoch_evaluate (p q : ℕ)
    (z : freeTerm (projectionOpenSystem a UX) (projectionOpenSystem b UY) p q ⟶
      modAb (externalSheaf a b F G))
    (J : CechRes.Idx UY.ι (q + 1)) (I : CechRes.Idx UX.ι (p + 1)) :
    ((rectangleFreeToCoch f a b F G UX UY p q z).val J.val).val I.val =
      freeToCoordinates (projectionOpenSystem a UX) (projectionOpenSystem b UY)
        (modAb (externalSheaf a b F G)) p q z J I :=
  congrFun (congrFun
    ((ProductCechComparison.rectangleCoordinates f a b F G UX UY p q).apply_symm_apply
      (freeToCoordinates (projectionOpenSystem a UX) (projectionOpenSystem b UY)
        (modAb (externalSheaf a b F G)) p q z)) J) I

theorem rectangleFreeToCoch_horizontal (p q : ℕ)
    (z : freeTerm (projectionOpenSystem a UX) (projectionOpenSystem b UY) p q ⟶
      modAb (externalSheaf a b F G)) :
    rectangleFreeToCoch f a b F G UX UY (p + 1) q
      (horizontalBoundary (projectionOpenSystem a UX) (projectionOpenSystem b UY) p q ≫ z) =
        (((ProductCechComparison.rectangleBicomplex f a b F G UX UY).d p (p + 1)).f q).hom
          (rectangleFreeToCoch f a b F G UX UY p q z) := by
  rw [ProductCechComparison.rectangleBicomplex_hdiff]
  apply (ProductCechComparison.rectangleCoordinates f a b F G UX UY (p + 1) q).injective
  funext J I
  change ((rectangleFreeToCoch f a b F G UX UY (p + 1) q (_ ≫ z)).val J.val).val I.val =
    (ProductCechComparison.horizontalSystem f a b F G UX UY J.val).d
      ((rectangleFreeToCoch f a b F G UX UY p q z).val J.val).val I.val
  rw [rectangleFreeToCoch_evaluate, horizontalBoundary_coordinates, System.d_apply,
    ← Finset.sum_attach I.val]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← rectangleFreeToCoch_evaluate f a b F G UX UY p q z J
    ⟨_, CechRes.card_erase_idx I i⟩]
  rfl

def horizontalEvaluation (p : ℕ) (J : Finset UY.ι) (I : Finset UX.ι) :
    concentratedCochains (ProductCechComparison.horizontalSystem f a b F G UX UY J) (p + 1) →+
      RSec (ProductCechComparison.rectangleAction f a b F G)
        (ProductCechComparison.rectangleOpen a b UX UY I J) where
  toFun c := c.val I
  map_zero' := rfl
  map_add' _ _ := rfl

theorem rectangleFreeToCoch_vertical (p q : ℕ)
    (z : freeTerm (projectionOpenSystem a UX) (projectionOpenSystem b UY) p q ⟶
      modAb (externalSheaf a b F G)) :
    rectangleFreeToCoch f a b F G UX UY p (q + 1)
      (verticalBoundary (projectionOpenSystem a UX) (projectionOpenSystem b UY) p q ≫ z) =
        (((ProductCechComparison.rectangleBicomplex f a b F G UX UY).X p).d q (q + 1)).hom
          (rectangleFreeToCoch f a b F G UX UY p q z) := by
  rw [ProductCechComparison.rectangleBicomplex_vdiff]
  apply (ProductCechComparison.rectangleCoordinates f a b F G UX UY p (q + 1)).injective
  funext J I
  change ((rectangleFreeToCoch f a b F G UX UY p (q + 1) (_ ≫ z)).val J.val).val I.val =
    ((ProductCechComparison.verticalSystem f a b F G UX UY p).d
      (rectangleFreeToCoch f a b F G UX UY p q z).val J.val).val I.val
  rw [rectangleFreeToCoch_evaluate, verticalBoundary_coordinates, System.d_apply]
  change _ = horizontalEvaluation f a b F G UX UY p J.val I.val
    (∑ j ∈ J.val, sgn j (J.val.erase j) •
      (ProductCechComparison.verticalSystem f a b F G UX UY p).ρ (Finset.erase_subset j J.val)
        ((rectangleFreeToCoch f a b F G UX UY p q z).val (J.val.erase j)))
  simp only [map_sum, map_zsmul]
  rw [← Finset.sum_attach J.val]
  apply Finset.sum_congr rfl
  intro j hj
  rw [← rectangleFreeToCoch_evaluate f a b F G UX UY p q z
    ⟨_, CechRes.card_erase_idx J j⟩ I]
  rfl

/-- The original geometric total differential is precomposition by the actual free boundary. -/
theorem productFreeToCoch_d (n : ℕ)
    (z : freeTotal (projectionOpenSystem a UX) (projectionOpenSystem b UY) n ⟶
      modAb (externalSheaf a b F G)) :
    productFreeToCoch f a b F G UX UY (n + 1)
      (DoubleCechAugmented.totalBoundary (projectionOpenSystem a UX) (projectionOpenSystem b UY) n ≫ z) =
      ((ProductCechComparison.rectangleTotal f a b F G UX UY).d n (n + 1)).hom
        (productFreeToCoch f a b F G UX UY n z) :=
  DoubleCechFreeDifferential.coefficientTotal_d
    (projectionOpenSystem a UX) (projectionOpenSystem b UY) (modAb (externalSheaf a b F G))
    (ProductCechComparison.rectangleBicomplex f a b F G UX UY)
    (rectangleFreeToCoch f a b F G UX UY)
    (rectangleFreeToCoch_horizontal f a b F G UX UY)
    (rectangleFreeToCoch_vertical f a b F G UX UY) n z

end ArithCoh.Mumford.ProductDoubleFreeDifferential
