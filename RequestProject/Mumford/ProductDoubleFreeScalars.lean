module

public import RequestProject.Mumford.ProductDoubleFreeCoordinates

/-! Scalar naturality for the actual free-Yoneda product coefficients. -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.Curves ArithCoh.SerreLambda

namespace ArithCoh.Mumford.ProductDoubleFreeScalars
open ExternalTensorSections DoubleCechExtAcyclic NatBicomplexCoordinates
  ProductDoubleFreeCoordinates

variable {R : Type} [CommRing R] {P X Y : Scheme.{0}}
  (f : X ⟶ Spec (.of R)) (a : P ⟶ X) (b : P ⟶ Y)
  (F : X.Modules) (G : Y.Modules)
  (UX : FiniteAffineCover X) (UY : FiniteAffineCover Y)
  [LinearOrder UX.ι] [LinearOrder UY.ι] [Fintype UX.ι] [Fintype UY.ι]

/-- Postcomposition with the original sheaf scalar action is the original
R-module action on the actual product bicomplex term. -/
theorem rectangleFreeToCoch_scalar (p q : ℕ)
    (z : DoubleCechFreeResolution.freeTerm (projectionOpenSystem a UX)
      (projectionOpenSystem b UY) p q ⟶ modAb (externalSheaf a b F G)) (r : R) :
    rectangleFreeToCoch f a b F G UX UY p q
      (z ≫ (ProductCechComparison.rectangleAction f a b F G).act r) =
        r • rectangleFreeToCoch f a b F G UX UY p q z := by
  apply (ProductCechComparison.rectangleCoordinates f a b F G UX UY p q).injective
  rw [map_smul]
  have hc (z) :
      ProductCechComparison.rectangleCoordinates f a b F G UX UY p q
        (rectangleFreeToCoch f a b F G UX UY p q z) =
      DoubleCechFreeResolution.freeToCoordinates (projectionOpenSystem a UX)
        (projectionOpenSystem b UY) (modAb (externalSheaf a b F G)) p q z :=
    (ProductCechComparison.rectangleCoordinates f a b F G UX UY p q).toAddEquiv.apply_symm_apply _
  rw [hc, hc]
  funext J I
  simp only [DoubleCechFreeResolution.freeToCoordinates_apply, Pi.smul_apply]
  rw [← Category.assoc, CechRes.sec_comp]
  rfl

/-- The same scalar naturality holds on the genuine finite total. -/
theorem productFreeToCoch_scalar (n : ℕ)
    (z : DoubleCechFreeResolution.freeTotal (projectionOpenSystem a UX)
      (projectionOpenSystem b UY) n ⟶ modAb (externalSheaf a b F G)) (r : R) :
    productFreeToCoch f a b F G UX UY n
      (z ≫ (ProductCechComparison.rectangleAction f a b F G).act r) =
        r • productFreeToCoch f a b F G UX UY n z := by
  apply (totalCoordinates (ProductCechComparison.rectangleBicomplex f a b F G UX UY)
    n).injective
  rw [map_smul]
  have hc (z) :
      totalCoordinates (ProductCechComparison.rectangleBicomplex f a b F G UX UY) n
        (productFreeToCoch f a b F G UX UY n z) =
      (fun pq : Diagonal n => rectangleFreeToCoch f a b F G UX UY pq.val.1 pq.val.2
        (DoubleCechFreeResolution.freeTotalComponents (projectionOpenSystem a UX)
          (projectionOpenSystem b UY) (modAb (externalSheaf a b F G)) n z pq)) :=
    (totalCoordinates (ProductCechComparison.rectangleBicomplex f a b F G UX UY)
      n).toAddEquiv.apply_symm_apply _
  rw [hc, hc]
  funext pq
  change rectangleFreeToCoch f a b F G UX UY pq.val.1 pq.val.2 (_ ≫ (z ≫ _)) =
    r • rectangleFreeToCoch f a b F G UX UY pq.val.1 pq.val.2 (_ ≫ z)
  rw [← Category.assoc]
  exact rectangleFreeToCoch_scalar f a b F G UX UY _ _ _ r

end ArithCoh.Mumford.ProductDoubleFreeScalars
