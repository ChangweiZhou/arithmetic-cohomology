import FaltingsRRActualResidueDifferentialExactness
import FaltingsRRActualResidueJacobian

/-! The original arithmetic ambient-to-horizontal generic map, with its SAME
actual kernel. Immediate consumer: actual local cotangent/Jacobian nonvanishing,
then the minimal finite norm in actualRRHorizontalConstant_canonical_restriction.
All schemes are the original arithmetic surface, projective ambient scheme and
finite horizontal divisor; no arbitrary-base endpoint is introduced. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.DRR.Divisor
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]
local instance actualResidueAmbientMapInstance1 : Algebra (𝓞 K) Γ(E.D,⊤) := coordinateAlgebra C.toProjectiveFlatRelativeCurve E
local instance actualResidueAmbientMapInstance2 : Field (primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E) :=
  primeHorizontalGenericField_field C.toProjectiveFlatRelativeCurve E

variable (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).Opens)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V)]

/-- The literal original composite section map followed by the actual generic
point map is an algebra map over the SAME arithmetic scalar ring. -/
def actualHorizontalAmbientToGeneric :
    letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra V
    Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V) →ₐ[𝓞 K]
      primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E := by
  letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra V
  refine { __ := (actualHorizontalOpenToGeneric C E _).comp ((E.ι ≫ C.embedding).app V).hom
           commutes' := ?_ }
  intro a
  have hs := ConcreteCategory.congr_hom (actualHorizontalAmbientScalarMap_restriction C E V) a
  have hscalar : (E.ι ≫ C.embedding).app V
      (algebraMap (𝓞 K) Γ(ArithCoh.Projective.space (𝓞 K) C.dimension,V) a) =
      E.D.presheaf.map (homOfLE
        (le_top : (E.ι ≫ C.embedding) ⁻¹ᵁ V ≤ ⊤)).op
          (algebraMap (𝓞 K) Γ(E.D,⊤) a) := hs
  change actualHorizontalOpenToGeneric C E _
    ((E.ι ≫ C.embedding).app V (algebraMap (𝓞 K) _ a)) = _
  rw [hscalar,actualHorizontalOpenToGeneric_global_restriction]
  exact (Algebra.TensorProduct.includeRight : Γ(E.D,⊤) →ₐ[𝓞 K]
    primeHorizontalGenericField C.toProjectiveFlatRelativeCurve E).commutes a

/-- The actual ambient kernel does not acquire any new equation at the
original horizontal generic point, by integrality of the actual divisor. -/
theorem actualHorizontalAmbientToGeneric_ker :
    letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra V
    RingHom.ker (actualHorizontalAmbientToGeneric C E V) =
      RingHom.ker ((E.ι ≫ C.embedding).app V).hom := by
  letI := (ArithCoh.Projective.structureMap (𝓞 K) C.dimension).sectionsAlgebra V
  ext r
  change actualHorizontalOpenToGeneric C E _ ((E.ι ≫ C.embedding).app V r) = 0 ↔
    (E.ι ≫ C.embedding).app V r = 0
  exact map_eq_zero_iff _ (actualHorizontalOpenToGeneric_injective C E _)

end ArithCoh.Faltings.RiemannRochConstruction
