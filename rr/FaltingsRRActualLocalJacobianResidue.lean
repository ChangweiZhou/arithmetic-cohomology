import FaltingsRRActualResidueGenericCoordinates
import FaltingsRRActualResidueJacobian

/-! The actual local Jacobian residue formula on omegaAdj(E)|E.
Final consumer: the minimal finite residue norm in
actualRRHorizontalConstant_canonical_restriction. The carrier, scalar map,
Cartier equation and signed Jacobian are all original geometric producers.
Overlap independence, Jacobian nonvanishing, and the trace-dual lattice
identification are still separate open proofs; no such endpoint is assumed. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance : Algebra (𝓞 K) Γ(E.D,⊤) := coordinateAlgebra C.toProjectiveFlatRelativeCurve E
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

variable (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]

include hV in
private theorem actualResidueDivisorOpen_le :
    (E.ι ≫ C.embedding) ⁻¹ᵁ V.1 ≤ E.ι ⁻¹ᵁ actualResidueFrameOpen C E k := by
  intro z hz
  exact hV hz

/-- The actual original signed Jacobian, as a scalar in the SAME generic field
as the original horizontal trace order. -/
def actualHorizontalRationalResidueJacobian :
    primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E :=
  actualHorizontalOpenToGeneric C E _ (actualHorizontalResidueJacobian C E k V hV hj ha)

/-- Local original frame coefficient divided by its produced signed Jacobian.
This concrete formula is the object whose overlap/lattice properties must be
proved, rather than an abstract residue-duality interface. -/
def actualHorizontalLocalJacobianResidue
    (s : Γ(actualHorizontalResidueRestriction C E, (E.ι ≫ C.embedding) ⁻¹ᵁ V.1)) :
    primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E :=
  actualHorizontalResidueGenericCoefficientOn C E k _
    (actualResidueDivisorOpen_le C E k V hV) s /
      actualHorizontalRationalResidueJacobian C E k V hV hj ha

/-- The exact coefficient identity has no undetermined normalization scalar.
The still-open nonvanishing proof is displayed explicitly. -/
theorem actualHorizontalLocalJacobianResidue_mul
    (hJ : actualHorizontalRationalResidueJacobian C E k V hV hj ha ≠ 0)
    (s : Γ(actualHorizontalResidueRestriction C E, (E.ι ≫ C.embedding) ⁻¹ᵁ V.1)) :
    actualHorizontalRationalResidueJacobian C E k V hV hj ha *
      actualHorizontalLocalJacobianResidue C E k V hV hj ha s =
      actualHorizontalResidueGenericCoefficientOn C E k _
        (actualResidueDivisorOpen_le C E k V hV) s := by
  unfold actualHorizontalLocalJacobianResidue
  exact mul_div_cancel₀ _ hJ

end ArithCoh.Faltings.RiemannRochConstruction
