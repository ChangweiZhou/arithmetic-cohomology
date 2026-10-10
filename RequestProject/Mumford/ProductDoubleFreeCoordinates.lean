module

public import RequestProject.Mumford.DoubleCechExtAcyclic

/-! The original rectangle free-Yoneda coefficients identify with the actual
R-linear product rectangle total, rather than a newly chosen total. -/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open ArithCoh.SheafCoh ArithCoh.SheafCech ArithCoh.Curves ArithCoh.SerreLambda

namespace ArithCoh.Mumford.ProductDoubleFreeCoordinates

open ExternalTensorSections DoubleCechExtAcyclic NatBicomplexCoordinates

variable {R : Type} [CommRing R] {P X Y : Scheme.{0}}
  (f : X ⟶ Spec (.of R)) (a : P ⟶ X) (b : P ⟶ Y)
  (F : X.Modules) (G : Y.Modules)
  (UX : FiniteAffineCover X) (UY : FiniteAffineCover Y)
  [LinearOrder UX.ι] [LinearOrder UY.ι] [Fintype UX.ι] [Fintype UY.ι]

/-- The free-Yoneda coefficients are the actual original R-linear rectangle
coefficients on the literal same opens. -/
def rectangleFreeToCoch (p q : ℕ) :
    (DoubleCechFreeResolution.freeTerm (projectionOpenSystem a UX)
      (projectionOpenSystem b UY) p q ⟶ modAb (externalSheaf a b F G)) ≃+
        ((ProductCechComparison.rectangleBicomplex f a b F G UX UY).X p).X q :=
  (DoubleCechFreeResolution.freeToCoordinates (projectionOpenSystem a UX)
    (projectionOpenSystem b UY) (modAb (externalSheaf a b F G)) p q).trans
      (ProductCechComparison.rectangleCoordinates f a b F G UX UY p q).toAddEquiv.symm

/-- Genuine finite total coordinates, with the original product rectangle total. -/
def productFreeToCoch (n : ℕ) :
    (DoubleCechFreeResolution.freeTotal (projectionOpenSystem a UX)
      (projectionOpenSystem b UY) n ⟶ modAb (externalSheaf a b F G)) ≃+
        (ProductCechComparison.rectangleTotal f a b F G UX UY).X n :=
  (DoubleCechFreeResolution.freeTotalComponents (projectionOpenSystem a UX)
    (projectionOpenSystem b UY) (modAb (externalSheaf a b F G)) n).trans
      ((AddEquiv.piCongrRight fun pq : Diagonal n =>
        rectangleFreeToCoch f a b F G UX UY pq.val.1 pq.val.2).trans
          (totalCoordinates (ProductCechComparison.rectangleBicomplex f a b F G UX UY)
            n).toAddEquiv.symm)

end ArithCoh.Mumford.ProductDoubleFreeCoordinates
