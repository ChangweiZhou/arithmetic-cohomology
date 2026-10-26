import FaltingsRRActualCompatibleArithmeticRow
import FaltingsRRActualCompatibleQuotientCoordinate
import FaltingsOriginalRestrictionCanonicalPointFrames

/-! CHECKED COMPONENT SOURCE. The actual quotient in arithmeticInsertion,
its original canonical divisor frame, and its original complex quotient H0.
No comparison is chosen to force the insertion square. -/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Module
open scoped TensorProduct
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.DRR
open ArithCoh.SerreLambda ArithCoh.DRR.Divisor ArithCoh.DRR.ComplexComparison
open ArithCoh.Archimedean ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.FiniteHermitian
namespace ArithCoh.Faltings.RiemannRochConstruction
open OriginalCompatibleExtension
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (N : C.X.Modules) (hN : LocallyRankOne N) (σ : K →+* ℂ)
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Q₀" => TwoTermH0 (commonCechTruncation C₀ (restrictQuot E.ι N))
local notation "qD" => curveInsertionQuotientData C₀ E N hN
local instance : AddCommGroup Q₀ := Submodule.addCommGroup _
local instance : Module (𝓞 K) Q₀ := Submodule.module _

def originalArithmeticQuotientPointH0 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    complexTerm (R := 𝓞 K) (K := K) Q₀ ≃ₗ[ℂ]
      HR (baseHom (complexFibreMap C₀ σ))
        (restrictQuot (arithmeticComplexSupportInclusion C₀ σ E) (complexLine C₀ σ N)) 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact
    (TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ Q₀).trans
      (((commonCechTruncationH0 C₀ (restrictQuot E.ι N)).baseChange (𝓞 K) ℂ _ _).trans
        (arithmeticOriginalQuotientH0 C₀ σ E N hN))

/-- The exact quotient lattice appearing in arithmeticInsertion. -/
def originalArithmeticQuotientPointExterior :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[𝓞 K] ((curveAcyclicQuotientData C₀ E N (hN := hN)).lattice : Submodule (𝓞 K) K)) ≃ₗ[ℂ]
      TopExterior (HR (baseHom (complexFibreMap C₀ σ))
        (restrictQuot (arithmeticComplexSupportInclusion C₀ σ E) (complexLine C₀ σ N)) 0) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact
    originalCompatibleQuotientPointExterior qD (originalArithmeticQuotientPointH0 C E N hN σ)

/-- The pullback of quotient coordinates cancels through its ORIGINAL H0
map, leaving exactly the already retained supported scalar extension. -/
theorem originalArithmeticQuotientPointH0_pullback :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (baseChangeEquiv (K := ℂ)
      (baseChangeEquiv (K := K) (curveInsertionQuotientH0 C₀ E N).symm)).trans
        (originalArithmeticQuotientPointH0 C E N hN σ) =
      originalSupportedCanonicalPointScalarExtension C₀ E N hN σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.ext
  intro t
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul z y =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero,map_zero]
    | add y w hy hw => simpa only [TensorProduct.tmul_add,map_add] using congrArg₂ (·+·) hy hw
    | tmul a s =>
      simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
        baseChangeEquiv, TensorProduct.AlgebraTensorModule.congr_tmul,
        LinearEquiv.refl_apply, originalArithmeticQuotientPointH0,
        originalSupportedCanonicalPointScalarExtension,
        TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, LinearEquiv.baseChange_tmul]
      congr 2
      change commonCechTruncationH0 C₀ (restrictQuot E.ι N)
        (((commonCechTruncationH0 C₀ (restrictQuot E.ι N)).trans
          (originalSupportedQuotientEquiv C₀ E N)).symm s) =
        (originalSupportedQuotientEquiv C₀ E N).symm s
      exact (commonCechTruncationH0 C₀ (restrictQuot E.ι N)).apply_symm_apply _

/-- Actual generic basis readback. It is the canonical numerator frame,
not a finBasis on the complex target and not the primal unit denominator. -/
theorem originalArithmeticQuotientPoint_basis :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (complexTermBasis qD).map (originalArithmeticQuotientPointH0 C E N hN σ) =
      originalSupportedCanonicalPointBasis C₀ E N hN σ := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  apply Module.Basis.eq_of_apply_eq
  intro i
  simp only [Module.Basis.map_apply, complexTermBasis,
    Module.Basis.baseChange_apply, curveInsertionQuotientData,
    IntegralDeterminantData.pullback]
  have h := LinearEquiv.congr_fun (originalArithmeticQuotientPointH0_pullback C E N hN σ)
    (1 ⊗ₜ[K] (curveAcyclicQuotientData C₀ E N (hN := hN)).basis i)
  simpa only [LinearEquiv.trans_apply, baseChangeEquiv,
    TensorProduct.AlgebraTensorModule.congr_tmul, LinearEquiv.refl_apply,
    originalSupportedCanonicalPointBasis, Module.Basis.map_apply,
    Module.Basis.baseChange_apply] using h

/-- The actual lattice vector b maps to σ(b) times its SAME canonical
quotient top frame. The primal pullback-unit scalar must still be retained
when converting this frame to originalSupportedUnitPointBasis. -/
@[simp] theorem originalArithmeticQuotientPointExterior_tmul
    (z : ℂ) (b : ((curveAcyclicQuotientData C₀ E N (hN := hN)).lattice : Submodule (𝓞 K) K)) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalArithmeticQuotientPointExterior C E N hN σ (z ⊗ₜ[𝓞 K] b) =
      (z * σ (b : K)) • topDetVector (originalSupportedCanonicalPointBasis C₀ E N hN σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have ht := originalCompatibleQuotientPointExterior_tmul
    (R := 𝓞 K) (K := K) (Q := Q₀)
    qD (originalArithmeticQuotientPointH0 C E N hN σ) z b
  have hframe := congrArg
    (fun a => (z * algebraMap K ℂ (b : K)) • topDetVector a)
    (originalArithmeticQuotientPoint_basis C E N hN σ)
  exact ht.trans hframe

end ArithCoh.Faltings.RiemannRochConstruction
