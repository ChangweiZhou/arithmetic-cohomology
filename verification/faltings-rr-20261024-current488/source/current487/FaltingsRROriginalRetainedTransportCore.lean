import FaltingsOriginalKappaLambdaAssembly

/-! CHECKED COMPONENT SOURCE. The same two original private transport
composition laws and original public arithmetic kappa determinant map,
with only the measured716 API/frontend repairs. No retained-generator,
Haar-frame, metric, residue, Green, or S6 construction is added.
The full original owner remains off endpoint. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR.Divisor ArithCoh.DRR.InsertionMaps ArithCoh.TwistGeneration
open ArithCoh.Archimedean ArithCoh.Archimedean.OrderedFamily ArithCoh.SerreLambda
open ArithCoh.Archimedean.ComplexPointInsertion ArithCoh.FiniteHermitian
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.Archimedean.ComplexPointInsertion.SequenceInsertionNaturality
open scoped Classical TensorProduct nonZeroDivisors
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- Only composition of the already existing exterior transports. -/
private theorem retainedTopTransport_trans
    {U V W : Type*} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (e : U ≃ₗ[ℂ] V) (f : V ≃ₗ[ℂ] W) :
    topExteriorTransport (e.trans f) =
      (topExteriorTransport e).trans (topExteriorTransport f) := by
  apply LinearEquiv.toLinearMap_injective
  apply topDetVector_linearMap_ext (Module.finBasis ℂ U)
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    topExteriorTransport_topDetVector]
  have hb : (Module.finBasis ℂ U).map (e.trans f) =
      ((Module.finBasis ℂ U).map e).map f := by
    apply Module.Basis.eq_of_apply_eq
    intro i
    rfl
  exact congrArg topDetVector hb

private theorem retainedCohomologyTransport_trans
    {U₀ U₁ V₀ V₁ W₀ W₁ : Type*}
    [AddCommGroup U₀] [Module ℂ U₀] [FiniteDimensional ℂ U₀]
    [AddCommGroup U₁] [Module ℂ U₁] [FiniteDimensional ℂ U₁]
    [AddCommGroup V₀] [Module ℂ V₀] [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁]
    (e₀ : U₀ ≃ₗ[ℂ] V₀) (e₁ : U₁ ≃ₗ[ℂ] V₁)
    (f₀ : V₀ ≃ₗ[ℂ] W₀) (f₁ : V₁ ≃ₗ[ℂ] W₁) :
    cohomologyExteriorTransport (e₀.trans f₀) (e₁.trans f₁) =
      (cohomologyExteriorTransport e₀ e₁).trans
        (cohomologyExteriorTransport f₀ f₁) := by
  apply LinearEquiv.toLinearMap_injective
  apply TensorProduct.ext'
  intro x ψ
  simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    cohomologyExteriorTransport_tmul, retainedTopTransport_trans]
  congr 1

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
local instance : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰
local notation "φ" => baseHom (complexFibreMap C σ)

variable (E : RelEffCartierDivisor C.f) (N : C.X.Modules) (hN : LocallyRankOne N)
local notation "M" => complexLine C σ N
local notation "hM" => complexLine_locallyRankOne C σ N hN
local notation "q" => arithmeticComplexSupportInclusion C σ E
local notation "A" => twistDown E.ι N
local notation "hA" => locallyRankOne_twistDown E.ι N E.cartier hN
local notation "S" => insertionSequence q M
local instance : Epi ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app M) :=
  closedImmersion_unit_epi q M hM

/-- The κ0/κ1 determinant map itself, with its actual arithmetic producer. -/
def arithmeticOriginalKernelPointLambdaEquiv :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    pointLambda C σ (complexLine C σ A) ≃ₗ[ℂ] pointLambda C σ (S).X₁ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact
    cohomologyExteriorTransport
      (LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 0)
        (arithmeticOriginalKernelCohomology_bijective C σ E N hN).1)
      (LinearEquiv.ofBijective (cohomologyLinearMap φ (arithmeticOriginalKernelSheafMap C σ E N) 1)
        (arithmeticOriginalKernelCohomology_bijective C σ E N hN).2)

end ArithCoh.Faltings.RiemannRochConstruction
