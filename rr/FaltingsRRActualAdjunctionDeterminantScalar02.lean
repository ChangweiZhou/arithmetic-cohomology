import FaltingsRRActualAdjunctionDeterminantCancel
import FaltingsRRActualAdjunctionDeterminantScalar

/-! SOURCE ONLY, NOT COMPILED. Actual generic scalar of the original
integral determinant pairing. The scalar is extracted from that map, not
supplied, selected from Picard equality, or fixed by a residue convention. -/
noncomputable section
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))
local notation "R" => 𝓞 K

end ArithCoh.Faltings.RiemannRochConstruction
