import RequestProject.Archimedean.ComplexFibreOriginalNormalizedAdjunction
import RequestProject.Archimedean.ConormalAdjunctionScalarExtension

/-!
PRIVATE SOURCE DRAFT, UNCOMPILED. This is an application of the existing
original normalized adjunction, not a new normalization. The original dual
normal generator and ordered conormal wedge are retained. The arbitrary
scalar-extension vector below will be the actual localized differential of
the SAME frozen ambient lift. No Spec(stalk) open-immersion is asserted.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Archimedean.ComplexFibreExtendedConormal
open ArithCoh.Archimedean.ComplexFibreNormalDeterminantFrame
open ArithCoh.Archimedean.ComplexFibreNestedAdjunctionReceiver
open ArithCoh.Archimedean.ComplexFibreNormalizedNestedAdjunction
open ArithCoh.Archimedean.ComplexFibreOriginalNormalizedAdjunction
open scoped TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (i : Fin (C.dimension + 1)) {S T : CommRingCat}
  (f : chartRing C.toProjectiveFlatRelativeCurve σ i ⟶ S) (g : S ⟶ T)
  [IsOpenImmersion (Spec.map (f ≫ g))]
  (k : C.regularImmersion.ι) (a : Spec T ⟶ (conormalCover C k).toScheme)
  (h : refinedChartMap C.toProjectiveFlatRelativeCurve σ i (f ≫ g) ≫
    complexFibreι C.toProjectiveFlatRelativeCurve σ = a ≫ (conormalCover C k).ι)
  (hSmooth : SmoothOfRelativeDimension 1
    (genericFibreMap C.toProjectiveFlatRelativeCurve))
  (q : Module.Basis (Fin 1) T (nestedKaehlerModule C σ i f g))

/-- The actual original normal generator, not a functional chosen by its
trace. Its evaluation is already fixed by nestedNormal_generator_evaluation. -/
def originalRRNormalGenerator :
    Module.Dual T (⋀[T]^C.codimension (nestedConormalModule C σ i f g)) :=
  normalDeterminantAssociativity C σ i f g
    ((dualDeterminantFrame (conormalBasis C σ i (f ≫ g) k a h)).symm 1)

/-- Literal insertion of the final ambient differential after the SAME
ordered original conormal basis. This map does not use adjunction's inverse. -/
def originalRRNormalizedGeneratorWedge :
    nestedAmbientModule C σ i f g →ₗ[T] nestedAdjunctionModule C σ i f g :=
  (TensorProduct.mk T _ _ (originalRRNormalGenerator C σ i f g k a h)).comp
    ((nestedAmbientDegreeEquiv C σ i f g).toLinearMap.comp
      (conormalWedgeMap (nestedCotangentInjection C σ i f g)
        (nestedEquationBasis C σ i f g k a h)))

theorem originalRRNormalizedGeneratorWedge_apply
    (x : nestedAmbientModule C σ i f g) :
    originalRRNormalizedGeneratorWedge C σ i f g k a h x =
      originalRRNormalGenerator C σ i f g k a h ⊗ₜ[T]
        nestedAmbientDegreeEquiv C σ i f g
          (exteriorPower.ιMulti T (C.codimension + 1)
            (Fin.snoc (fun j => nestedCotangentInjection C σ i f g
              (nestedEquationBasis C σ i f g k a h j)) x)) := rfl

/-- Exact existing normalized lift, recorded as a map equality before
extending scalars to the actual stalk or point. -/
theorem originalRRNormalizedAdjunction_generatorWedge :
    (normalizedNestedAdjunction C σ i f g k a h hSmooth q).toLinearMap.comp
      (originalRRNormalizedGeneratorWedge C σ i f g k a h) =
    nestedKaehlerProjection C σ i f g := by
  ext x
  exact normalizedNestedAdjunction_generator_lift C σ i f g k a h hSmooth q x

variable (R : Type*) [CommRing R] [Algebra T R]

/-- Every extended ambient vector is allowed. In the residue application R
is the genuine curve stalk, then its residue field. The identity is scalar
extension of the actual original map equality, not a new compatibility input. -/
theorem originalRRNormalizedAdjunction_scalarExtension_generatorWedge
    (x : R ⊗[T] nestedAmbientModule C σ i f g) :
    ((normalizedNestedAdjunction C σ i f g k a h hSmooth q).toLinearMap.baseChange R)
      ((originalRRNormalizedGeneratorWedge C σ i f g k a h).baseChange R x) =
    (nestedKaehlerProjection C σ i f g).baseChange R x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x =>
      simp only [LinearMap.baseChange_tmul]
      exact congrArg (fun z => s ⊗ₜ[T] z)
        (congrArg (fun u => u x)
          (originalRRNormalizedAdjunction_generatorWedge C σ i f g k a h hSmooth q))

/-- Applying the original sheaf map to the literal receiver gives exactly
the same normalization. This uses the accepted original map, not merely a
Picard class or an independently selected differential identification. -/
theorem originalRRNormalizedAdjunction_originalSheaf_generatorWedge
    (W : (Spec T).Opens) (x : nestedAmbientModule C σ i f g) :
    (originalNormalizedAdjunctionIso C σ i f g k a h hSmooth q).hom.app W
      ((ArithCoh.Archimedean.ComplexFibreOmegaAdjunctionAssembly.omegaAdjNestedIso
        C σ i f g k a h).inv.app W
          (tilde.toOpen (nestedAdjunctionModule C σ i f g) W
            (originalRRNormalizedGeneratorWedge C σ i f g k a h x))) =
    tilde.toOpen (nestedKaehlerModule C σ i f g) W
      (nestedKaehlerProjection C σ i f g x) := by
  rw [originalRRNormalizedGeneratorWedge_apply]
  rw [originalNormalizedAdjunction_lift]
  rw [originalRRNormalGenerator, nestedNormal_generator_evaluation, one_smul]

/-- Canonical exterior/dual scalar map on the literal original adjunction
source. Its definition does not use normalized adjunction or its inverse. -/
def originalRRNormalizedScalarSource :
    (R ⊗[T] nestedAdjunctionModule C σ i f g) →ₗ[R]
      (Module.Dual R (⋀[R]^C.codimension (R ⊗[T] nestedConormalModule C σ i f g)) ⊗[R]
        (⋀[R]^C.dimension (R ⊗[T] nestedAmbientModule C σ i f g))) :=
  (TensorProduct.map
    (topExteriorDualScalarExtension (S := R) (nestedEquationBasis C σ i f g k a h))
    (scalarExtensionExteriorMap (R := T) (S := R) C.dimension)).comp
      (TensorProduct.AlgebraTensorModule.distribBaseChange T R
        (Module.Dual T (⋀[T]^C.codimension (nestedConormalModule C σ i f g)))
        (⋀[T]^C.dimension (nestedAmbientModule C σ i f g))).toLinearMap

/-- The original unit normal functional after canonical dual scalar extension. -/
def originalRRScalarNormalGenerator :
    Module.Dual R (⋀[R]^C.codimension (R ⊗[T] nestedConormalModule C σ i f g)) :=
  topExteriorDualScalarExtension (S := R) (nestedEquationBasis C σ i f g k a h)
    ((1:R) ⊗ₜ[T] originalRRNormalGenerator C σ i f g k a h)

theorem originalRRScalarNormalGenerator_evaluation :
    originalRRScalarNormalGenerator C σ i f g k a h R
      (exteriorPower.ιMulti R C.codimension
        ((nestedEquationBasis C σ i f g k a h).baseChange R)) = 1 := by
  rw [originalRRScalarNormalGenerator, topExteriorDualScalarExtension_basis_eval,
    originalRRNormalGenerator, nestedNormal_generator_evaluation, map_one, mul_one]

/-- The literal exterior expression of the extended generator insertion.
This is what the actual equation-change wedge compares to the point Koszul
class. The degree cast preserves the SAME order; no sign is discarded. -/
theorem originalRRNormalizedScalarSource_generatorWedge
    (x : R ⊗[T] nestedAmbientModule C σ i f g) :
    originalRRNormalizedScalarSource C σ i f g k a h R
      ((originalRRNormalizedGeneratorWedge C σ i f g k a h).baseChange R x) =
    originalRRScalarNormalGenerator C σ i f g k a h R ⊗ₜ[R]
      exteriorDegreeEquiv (R := R) C.codimension_add_one
        (conormalWedgeMap ((nestedCotangentInjection C σ i f g).baseChange R)
          ((nestedEquationBasis C σ i f g k a h).baseChange R) x) := by
  let rhs : (R ⊗[T] nestedAmbientModule C σ i f g) →ₗ[R]
      (Module.Dual R (⋀[R]^C.codimension (R ⊗[T] nestedConormalModule C σ i f g)) ⊗[R]
        (⋀[R]^C.dimension (R ⊗[T] nestedAmbientModule C σ i f g))) :=
    (TensorProduct.mk R _ _ (originalRRScalarNormalGenerator C σ i f g k a h R)).comp
      ((exteriorDegreeEquiv (R := R) C.codimension_add_one).toLinearMap.comp
        (conormalWedgeMap ((nestedCotangentInjection C σ i f g).baseChange R)
          ((nestedEquationBasis C σ i f g k a h).baseChange R)))
  change _ = rhs x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x =>
      have hOne :
          originalRRNormalizedScalarSource C σ i f g k a h R
            ((originalRRNormalizedGeneratorWedge C σ i f g k a h).baseChange R
              ((1:R) ⊗ₜ[T] x)) = rhs ((1:R) ⊗ₜ[T] x) := by
        rw [LinearMap.baseChange_tmul, originalRRNormalizedGeneratorWedge_apply]
        change topExteriorDualScalarExtension (S := R)
            (nestedEquationBasis C σ i f g k a h)
            ((1:R) ⊗ₜ[T] originalRRNormalGenerator C σ i f g k a h) ⊗ₜ[R]
          scalarExtensionExteriorMap (R := T) (S := R) C.dimension
            ((1:R) ⊗ₜ[T] nestedAmbientDegreeEquiv C σ i f g
              (exteriorPower.ιMulti T (C.codimension+1)
                (Fin.snoc (fun j => nestedCotangentInjection C σ i f g
                  (nestedEquationBasis C σ i f g k a h j)) x))) = _
        simp only [LinearMap.comp_apply, originalRRScalarNormalGenerator, rhs,
          conormalWedgeMap, nestedAmbientDegreeEquiv_wedge,
          scalarExtensionExteriorMap_tmul_wedge, one_smul,
          exteriorDegreeEquiv_wedge]
        simp only [TensorProduct.mk_apply, LinearEquiv.coe_coe, LinearMap.coe_mk,
          AddHom.coe_mk, exteriorDegreeEquiv_wedge]
        refine congrArg (fun v => _ ⊗ₜ[R] exteriorPower.ιMulti R C.dimension v) ?_
        funext d
        have hv : (fun u : Fin (C.codimension+1) =>
            (1:R) ⊗ₜ[T] (Fin.snoc (α := fun _ => nestedAmbientModule C σ i f g)
              (fun j => nestedCotangentInjection C σ i f g
                (nestedEquationBasis C σ i f g k a h j)) x u)) =
          Fin.snoc (α := fun _ => R ⊗[T] nestedAmbientModule C σ i f g)
            (fun j => (nestedCotangentInjection C σ i f g).baseChange R
              ((nestedEquationBasis C σ i f g k a h).baseChange R j))
            ((1:R) ⊗ₜ[T] x) := by
          funext u
          refine Fin.lastCases ?_ (fun j => ?_) u
          · simp only [Fin.snoc_last]
          · simp only [Fin.snoc_castSucc, Module.Basis.baseChange_apply,
              LinearMap.baseChange_tmul]
        exact congrFun hv (Fin.cast C.codimension_add_one.symm d)
      have hsmul : s ⊗ₜ[T] x = s • ((1:R) ⊗ₜ[T] x) := by
        simp only [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hsmul, map_smul, map_smul, map_smul, hOne]

end ArithCoh.Faltings.RiemannRochConstruction
