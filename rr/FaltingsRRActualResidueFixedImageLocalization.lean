import FaltingsRRActualResiduePrincipalCover

/-! Every actual principal chart localizes the SAME fixed original native
residue H0 image to the ORIGINAL finite-order trace dual. Consumed by unit-ideal
cover descent and minimal finite norm in intrinsic arithmetic-surface FRR. -/
noncomputable section
namespace ArithCoh.Faltings.RiemannRochConstruction

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Projective ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor
attribute [local instance] actualBasicSectionsCoordinateAlgebra actualResiduePrincipalOrderCommRing
  localTraceCoordinateFinite localTraceGenericField localTraceBaseFieldAlgebra localTraceBaseFieldTower
  localTraceGenericAlgebra localTraceGenericTower localTraceOriginalGenericTower
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

/-- Every genuine principal chart compares the SAME FIXED original native
H0 image with the ORIGINAL local finite-order trace dual. Chart identity is
proved by the actual geometric map,not supplied as a lattice interface. -/
def actualHorizontalFixedResidueH0Image_principal_traceDual
    (P : Ideal (𝓞 K)) [P.IsPrime] (hP : P ≠ ⊥)
    (k : actualResidueFrameIndex C)
    (V : (space (𝓞 K) C.dimension).affineOpens)
    (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
    (hj : V.1 ≤ C.regularImmersion.U k.1)
    (ha : V.1 ≤ standardOpen (𝓞 K) C.dimension k.2.1)
    [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
    (a : ActualResiduePrincipalChart C E) := by
  let A := Localization.AtPrime P
  let S := Localization.Away (Algebra.TensorProduct.includeRight (R := 𝓞 K) (A := A) a.denominator)
  let L := primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E
  let B := actualHorizontalLocalTraceOrder C.toProjectiveFlatRelativeCurve E P
  let η := actualHorizontalNativePrincipalToGeneric C E P a.denominator a.denominator_ne_zero
  letI : Algebra S L := η.toRingHom.toAlgebra
  letI : IsScalarTower A S L := IsScalarTower.of_algebraMap_eq (fun x => (η.commutes x).symm)
  let Z : (space (𝓞 K) C.dimension).affineOpens :=
    ⟨(space (𝓞 K) C.dimension).basicOpen a.second,
      ((standardOpen_isAffine (𝓞 K) C.dimension a.frame.2.1).basicOpen a.first).basicOpen a.second⟩
  let hZa : Z.1 ≤ standardOpen (𝓞 K) C.dimension a.frame.2.1 :=
    ((space (𝓞 K) C.dimension).basicOpen_le a.second).trans
      ((space (𝓞 K) C.dimension).basicOpen_le a.first)
  letI : Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ Z.1) := a.nonempty
  have result : Submodule.span S (actualHorizontalResidueH0Image C E k V hV hj ha : Set L) =
      Submodule.span S (Submodule.traceDual A K (1 : Submodule B L) : Set L) := by
    rw [actualHorizontalResidueH0Image_independent C E k a.frame V Z hV a.frame_le hj a.normal_le ha hZa]
    exact actualHorizontalResidueH0Image_local_traceDual C E P hP a.frame a.first a.second
      a.frame_le a.normal_le a.denominator a.denominator_ne_zero a.preimage
  exact result

end ArithCoh.Faltings.RiemannRochConstruction
