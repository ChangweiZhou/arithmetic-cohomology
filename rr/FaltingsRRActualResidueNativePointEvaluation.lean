import FaltingsRRActualResiduePointCoefficient
import FaltingsRRActualResidueSupportedNormProduct

/-! Literal original native residue-H0 evaluated through actual point fibres.
Immediate intrinsic FRR consumer: original complex residue determinant/norm.
No point/evaluation/residue or metric compatibility premise. -/
noncomputable section
open scoped TensorProduct nonZeroDivisors
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.RelativeCanonical ArithCoh.Curves ArithCoh.DRR.Divisor
open ArithCoh.SerreLambda ArithCoh.SheafCoh ArithCoh.Archimedean
namespace ArithCoh.Faltings.RiemannRochConstruction
attribute [local instance] actualBasicSectionsCoordinateAlgebra RestrictScalars.moduleOrig
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f) [IsIntegral E.D]

/-- Actual original H0 section,through SAME accepted H0/sections equivalence. -/
def actualHorizontalResidueH0GlobalSection (w : actualHorizontalResidueH0 C E) :
    Γ(actualHorizontalResidueRestriction C E,⊤) :=
  rsLinearEquiv (𝓞 K) Γ(E.D,⊤) Γ(actualHorizontalResidueRestriction C E,⊤)
    (actualHorizontalResidueH0SectionsEquiv C E w)

/-- Restriction of that actual native section to ORIGINAL residue frame. -/
def actualHorizontalResidueH0FrameSection (k : actualResidueFrameIndex C)
    (w : actualHorizontalResidueH0 C E) :
    Γ(actualHorizontalResidueRestriction C E,E.ι ⁻¹ᵁ actualResidueFrameOpen C E k) :=
  (actualHorizontalResidueRestriction C E).presheaf.map (homOfLE le_top).op
    (actualHorizontalResidueH0GlobalSection C E w)

variable (k : actualResidueFrameIndex C)
  (V : (ArithCoh.Projective.space (𝓞 K) C.dimension).affineOpens)
  (hV : C.embedding ⁻¹ᵁ V.1 ≤ actualResidueFrameOpen C E k)
  (hj : V.1 ≤ C.regularImmersion.U k.1)
  (ha : V.1 ≤ ArithCoh.Projective.standardOpen (𝓞 K) C.dimension k.2.1)
  [Nonempty ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)]
  (σ : K →+* ℂ) (i : actualHorizontalResidueSupportIndex C E σ)

/-- Literal native H0 enters ACTUAL point pullback adjunction and ACTUAL
frame coordinate,then divides by ACTUAL point value of SAME original J. -/
def actualHorizontalResidueH0PointValue (w : actualHorizontalResidueH0 C E) : ℂ :=
  actualHorizontalResiduePointFibreCoordinate C E k V hV σ i
    (actualHorizontalResidueLocalPointSection C E k V hV σ i
      (actualHorizontalResidueH0FrameSection C E k w)) /
    actualHorizontalResidueOpenPointEvaluation C E σ i ((E.ι ≫ C.embedding) ⁻¹ᵁ V.1)
      (actualHorizontalResidueJacobian C E k V hV hj ha)

/-- SAME native-H0 map computes actual geometric point residue values. -/
theorem actualHorizontalResidueH0PointValue_eq_embedding (w : actualHorizontalResidueH0 C E) :
    letI : Algebra K ℂ := σ.toAlgebra
    actualHorizontalResidueH0PointValue C E k V hV hj ha σ i w =
      actualHorizontalResidueSupportEmbedding C E σ i
        (actualHorizontalResidueH0ToGeneric C E k V hV hj ha w) := by
  letI : Algebra K ℂ := σ.toAlgebra
  unfold actualHorizontalResidueH0PointValue
  rw [actualHorizontalResiduePointFibreCoordinate_div_jacobian]
  apply congrArg (actualHorizontalResidueSupportEmbedding C E σ i)
  change actualHorizontalLocalJacobianResidue C E k V hV hj ha
    ((actualHorizontalResidueRestriction C E).presheaf.map _
      (actualHorizontalResidueH0FrameSection C E k w)) =
    actualHorizontalLocalJacobianResidue C E k V hV hj ha
      ((actualHorizontalResidueRestriction C E).presheaf.map _
        (actualHorizontalResidueH0GlobalSection C E w))
  congr 1
  unfold actualHorizontalResidueH0FrameSection
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

/-- Actual geometric point value as an arithmetic linear map. Linearity
is derived from the proved SAME point/native coefficient equality. -/
def actualHorizontalResidueH0PointLinear :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)).toAlgebra
    actualHorizontalResidueH0 C E →ₗ[𝓞 K] ℂ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq' rfl
  exact (((actualHorizontalResidueSupportEmbedding C E σ i).toLinearMap.restrictScalars (𝓞 K)).comp
    (actualHorizontalResidueH0ToGeneric C E k V hV hj ha)).copy
      (actualHorizontalResidueH0PointValue C E k V hV hj ha σ i)
      (funext (actualHorizontalResidueH0PointValue_eq_embedding C E k V hV hj ha σ i))

/-- Actual point evaluation extended by the tensor universal property. -/
def actualHorizontalResidueH0PointGenericLinear :
    letI : Algebra K ℂ := σ.toAlgebra
    (K ⊗[𝓞 K] actualHorizontalResidueH0 C E) →ₗ[K] ℂ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq' rfl
  exact (actualHorizontalResidueH0PointLinear C E k V hV hj ha σ i).liftBaseChange K

/-- WHOLE native generic evaluation square commutes,not only pure generators. -/
theorem actualHorizontalResidueH0PointGenericLinear_eq :
    letI : Algebra K ℂ := σ.toAlgebra
    actualHorizontalResidueH0PointGenericLinear C E k V hV hj ha σ i =
      (actualHorizontalResidueSupportEmbedding C E σ i).toLinearMap.comp
        (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha).toLinearMap := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := ((algebraMap K ℂ).comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq' rfl
  ext w
  change (1 : K) • actualHorizontalResidueH0PointValue C E k V hV hj ha σ i w =
    actualHorizontalResidueSupportEmbedding C E σ i
      (actualHorizontalResidueH0GenericEquiv C E k V hV hj ha (1 ⊗ₜ[𝓞 K] w))
  rw [one_smul,actualHorizontalResidueH0GenericEquiv_tmul,one_smul]
  exact actualHorizontalResidueH0PointValue_eq_embedding C E k V hV hj ha σ i w

end ArithCoh.Faltings.RiemannRochConstruction
