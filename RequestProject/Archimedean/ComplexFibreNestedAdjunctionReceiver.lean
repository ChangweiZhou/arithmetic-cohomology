import RequestProject.Archimedean.ComplexFibreNormalDeterminantFrame
import RequestProject.Archimedean.ComplexFibreAmbientCanonicalNormalization

/-!
# Literal nested receivers for the actual normal and ambient factors

The intrinsic local adjunction receiver retains both scalar extensions
A → S → T. This file transports the already normalized actual factors to
that literal receiver. The conormal determinant is transported by the
inverse dual of the exterior associativity isomorphism. No basis or
comparison is supplied as an additional premise.
-/

noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.RelativeCanonical
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
open ArithCoh.Archimedean.ComplexFibreAmbientDifferentialFrame
open ArithCoh.Archimedean.ComplexFibreAmbientCanonicalFactor
open scoped TensorProduct ChangeOfRings

namespace ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver

private def exteriorEquiv
    {R : Type} [CommRing R] {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (n : ℕ) (e : M ≃ₗ[R] N) :
    (⋀[R]^n M) ≃ₗ[R] (⋀[R]^n N) :=
  LinearEquiv.ofLinear (exteriorPower.map n e.toLinearMap)
    (exteriorPower.map n e.symm.toLinearMap)
    (by
      have h : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
        ext x
        exact e.apply_symm_apply x
      rw [← exteriorPower.map_comp, h, exteriorPower.map_id])
    (by
      have h : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
        ext x
        exact e.symm_apply_apply x
      rw [← exteriorPower.map_comp, h, exteriorPower.map_id])

private theorem exteriorEquiv_wedge
    {R : Type} [CommRing R] {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (n : ℕ) (e : M ≃ₗ[R] N) (v : Fin n → M) :
    exteriorEquiv n e (exteriorPower.ιMulti R n v) =
      exteriorPower.ιMulti R n (e ∘ v) :=
  exteriorPower.map_apply_ιMulti (n := n) e.toLinearMap v

private theorem inverseDual_exterior_wedge
    {R : Type} [CommRing R] {M N : Type} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (n : ℕ) (e : M ≃ₗ[R] N)
    (φ : Module.Dual R (⋀[R]^n M)) (v : Fin n → M) :
    (exteriorEquiv n e).symm.dualMap φ
      (exteriorPower.ιMulti R n (e ∘ v)) = φ (exteriorPower.ιMulti R n v) := by
  rw [← exteriorEquiv_wedge n e v]
  exact congrArg φ ((exteriorEquiv n e).symm_apply_apply _)

variable {K : Type} [Field K] [NumberField K]
variable (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
variable (i : Fin (C.dimension + 1)) {S T : CommRingCat}
variable (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ S) (g : S ⟶ T)

/-- The literal twice-extended original polynomial conormal. -/
abbrev nestedConormalModule : ModuleCat T :=
  (ModuleCat.extendScalars g.hom).obj
    ((ModuleCat.extendScalars f.hom).obj
      (polynomialConormalModule C.toProjectiveFlatRelativeCurve σ i))

/-- The literal twice-extended ambient differential module. -/
abbrev nestedAmbientModule : ModuleCat T :=
  (ModuleCat.extendScalars g.hom).obj
    ((ModuleCat.extendScalars f.hom).obj
      (polynomialAmbientModule C.toProjectiveFlatRelativeCurve σ i))

/-- Canonical associativity from the actual composite refinement. -/
def conormalAssociativity :
    extendedConormalModule C.toProjectiveFlatRelativeCurve σ i (f ≫ g) ≅
      nestedConormalModule C σ i f g :=
  (ModuleCat.extendScalarsComp f.hom g.hom).app
    (polynomialConormalModule C.toProjectiveFlatRelativeCurve σ i)

/-- The same canonical associativity on the actual ambient module. -/
def ambientAssociativity :
    extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i (f ≫ g) ≅
      nestedAmbientModule C σ i f g :=
  (ModuleCat.extendScalarsComp f.hom g.hom).app
    (polynomialAmbientModule C.toProjectiveFlatRelativeCurve σ i)

/-- The normal factor uses the inverse-dual orientation. -/
def normalDeterminantAssociativity :
    Module.Dual T
      (⋀[T]^C.codimension
        (extendedConormalModule C.toProjectiveFlatRelativeCurve σ i (f ≫ g))) ≃ₗ[T]
      Module.Dual T (⋀[T]^C.codimension (nestedConormalModule C σ i f g)) :=
  (exteriorEquiv C.codimension (conormalAssociativity C σ i f g).toLinearEquiv).symm.dualMap

/-- The ambient factor uses the covariant exterior orientation. -/
def ambientDeterminantAssociativity :
    (⋀[T]^C.dimension
      (extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i (f ≫ g))) ≃ₗ[T]
      (⋀[T]^C.dimension (nestedAmbientModule C σ i f g)) :=
  exteriorEquiv C.dimension (ambientAssociativity C σ i f g).toLinearEquiv

/-- The full literal nested domain, before identifying the local conormal rank. -/
abbrev nestedAdjunctionModule : ModuleCat T :=
  ModuleCat.of T
    ((Module.Dual T (⋀[T]^C.codimension (nestedConormalModule C σ i f g))) ⊗[T]
      (⋀[T]^C.dimension (nestedAmbientModule C σ i f g)))

/-- Both canonical transports, in normal-then-ambient order. -/
def adjunctionAssociativity :
    ((Module.Dual T
      (⋀[T]^C.codimension
        (extendedConormalModule C.toProjectiveFlatRelativeCurve σ i (f ≫ g)))) ⊗[T]
      (⋀[T]^C.dimension
        (extendedAmbientModule C.toProjectiveFlatRelativeCurve σ i (f ≫ g)))) ≃ₗ[T]
      nestedAdjunctionModule C σ i f g :=
  TensorProduct.congr (normalDeterminantAssociativity C σ i f g)
    (ambientDeterminantAssociativity C σ i f g)

variable [IsOpenImmersion (Spec.map (f ≫ g))]
variable (k : C.regularImmersion.ι)
variable (a : Spec T ⟶ (conormalCover C k).toScheme)
variable (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g) ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ = a ≫ (conormalCover C k).ι)

/-- The original arithmetic equation basis on the literal nested carrier. -/
def nestedEquationBasis :
    Module.Basis (Fin C.codimension) T (nestedConormalModule C σ i f g) :=
  (conormalBasis C σ i (f ≫ g) k a h).map
    (conormalAssociativity C σ i f g).toLinearEquiv

/-- The original ordered ambient basis on the literal nested carrier. -/
def nestedAmbientBasis :
    Module.Basis (Fin C.dimension) T (nestedAmbientModule C σ i f g) :=
  (extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i (f ≫ g)).map
    (ambientAssociativity C σ i f g).toLinearEquiv

/-- The original normal line lands in the literal nested dual determinant. -/
def nestedNormalFactorIso :
    (complexLine C.toProjectiveFlatRelativeCurve σ (arithmeticNormalDeterminant C)).restrict
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g)) ≅
      tilde (ModuleCat.of T
        (Module.Dual T (⋀[T]^C.codimension (nestedConormalModule C σ i f g)))) :=
  normalFactorIso C σ i (f ≫ g) k a h ≪≫
    (tilde.functor T).mapIso (normalDeterminantAssociativity C σ i f g).toModuleIso

/-- The original ambient line lands in the literal nested top determinant. -/
def nestedAmbientFactorIso :
    (complexLine C.toProjectiveFlatRelativeCurve σ (arithmeticAmbientCanonical C)).restrict
        (refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g)) ≅
      tilde (ModuleCat.of T (⋀[T]^C.dimension (nestedAmbientModule C σ i f g))) :=
  ambientFactorIso C σ i (f ≫ g) ≪≫
    (tilde.functor T).mapIso (ambientDeterminantAssociativity C σ i f g).toModuleIso

/-- The dual generator still evaluates to one on the transported original
ordered equation wedge. No reciprocal determinant is suppressed. -/
theorem nestedNormal_generator_evaluation :
    normalDeterminantAssociativity C σ i f g
      ((dualDeterminantFrame (conormalBasis C σ i (f ≫ g) k a h)).symm 1)
      (exteriorPower.ιMulti T C.codimension (nestedEquationBasis C σ i f g k a h)) = 1 := by
  exact (inverseDual_exterior_wedge C.codimension
    (conormalAssociativity C σ i f g).toLinearEquiv
    ((dualDeterminantFrame (conormalBasis C σ i (f ≫ g) k a h)).symm 1)
    (conormalBasis C σ i (f ≫ g) k a h)).trans
    (normalFactor_generator_evaluation C σ i (f ≫ g) k a h)

/-- The original projective sign is unchanged by canonical associativity. -/
theorem nestedAmbient_signed_generator :
    ambientDeterminantAssociativity C σ i f g
      ((signedAmbientDeterminantFrame C.toProjectiveFlatRelativeCurve σ i (f ≫ g)).symm 1) =
      (-1 : T) ^ i.val • exteriorPower.ιMulti T C.dimension (nestedAmbientBasis C σ i f g) := by
  rw [signedAmbientDeterminantFrame_symm_one, map_smul]
  exact congrArg (fun z => (-1 : T) ^ i.val • z)
    (exteriorEquiv_wedge C.dimension (ambientAssociativity C σ i f g).toLinearEquiv
      (extendedAmbientBasis C.toProjectiveFlatRelativeCurve σ i (f ≫ g)))

end ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
