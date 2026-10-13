module

public import RequestProject.RelativeCanonical.ConormalSheaf
public import RequestProject.RelativeCanonical.PullbackLocalFramesCore
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! The unchanged original finite-flat effective Cartier divisor record.
Prepared extraction, not yet checked. -/
@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory ArithCoh.RelativeCanonical
namespace ArithCoh.DRR.Divisor
variable {R : Type} [CommRing R] {X : Scheme.{0}}

/-- **An effective relative Cartier divisor finite flat over `S = Spec R`**: a closed subscheme
`D ⊂ X`, finite and flat over `S`, whose ideal sheaf is invertible. -/
structure RelEffCartierDivisor (p : X ⟶ Spec (CommRingCat.of R)) where
  /-- The divisor, as a scheme. -/
  D : Scheme.{0}
  /-- Its closed immersion into `X`. -/
  ι : D ⟶ X
  [isClosedImmersion : IsClosedImmersion ι]
  /-- `D` is finite over `S`. -/
  [isFinite : IsFinite (ι ≫ p)]
  /-- `D` is flat over `S`. -/
  [flat : Flat (ι ≫ p)]
  /-- The ideal sheaf of `D` is invertible: `D` is an effective Cartier divisor. -/
  cartier : LocallyRankOne (immersionIdealSheaf ι)

attribute [instance] RelEffCartierDivisor.isClosedImmersion RelEffCartierDivisor.isFinite
  RelEffCartierDivisor.flat

namespace RelEffCartierDivisor

variable {p : X ⟶ Spec (CommRingCat.of R)} (E : RelEffCartierDivisor p)

/-- The divisor is affine, being finite over the affine base. -/
instance isAffine : IsAffine E.D := isAffine_of_isAffineHom (E.ι ≫ p)


end RelEffCartierDivisor
end ArithCoh.DRR.Divisor
