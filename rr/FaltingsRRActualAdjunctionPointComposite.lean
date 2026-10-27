import FaltingsRRActualAdjunctionPointCoordinate
import FaltingsRRActualAdjunctionUnitPoint
import FaltingsRROriginalSerreCoefficient

/-! SOURCE ONLY / UNCOMPILED. Literal conjugation of the four ORIGINAL
integral adjunction arrows into the original pointLambda and quotient
exterior carriers. No norm or row-compatibility hypothesis is used. -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
open AlgebraicGeometry CategoryTheory NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
open ArithCoh.DRR.Divisor ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.FiniteHermitian
open scoped Classical TensorProduct
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (E : RelEffCartierDivisor C.f)
  (hO : LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf))
  (σ : K →+* ℂ)
local notation "R" => 𝓞 K
local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => immersionIdealSheaf E.ι
local notation "SO" => arithmeticSerreTarget C O hO
local notation "SI" => arithmeticSerreTarget C I E.cartier
local notation "hSO" => arithmeticSerreTarget_locallyRankOne C O hO
local notation "hSI" => arithmeticSerreTarget_locallyRankOne C I E.cartier
local notation "B" => (originalSupportedUnitDetData C₀ E).lattice
local notation "W" => originalAdjunctionDualQuotientDet C E
local notation "Q[" L "]" => HR (baseHom (complexFibreMap C₀ σ))
  (restrictQuot (arithmeticComplexSupportInclusion C₀ σ E) (complexLine C₀ σ L)) 0
local notation "λ[" L "]" => pointLambda C₀ σ (complexLine C₀ σ L)
local notation "eI" => originalArithmeticPointLambdaEquiv C I E.cartier σ
local notation "eO" => originalArithmeticPointLambdaEquiv C O hO σ
local notation "eSO" => originalArithmeticPointLambdaEquiv C SO hSO σ
local notation "eSI" => originalArithmeticPointLambdaEquiv C SI hSI σ

/-- The genuine canonical unit determinant conversion, followed by the
original arithmetic quotient map. -/
def originalAdjunctionCanonicalUnitPointExterior :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (ℂ ⊗[R] (B : Submodule R K)) ≃ₗ[ℂ] TopExterior Q[O] :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  ((originalAdjunctionPullbackUnitDet C E hO).symm.baseChange R ℂ _ _).trans
    (originalArithmeticQuotientPointExterior C E O hO σ)

@[simp] theorem originalAdjunctionCanonicalUnitPointExterior_tmul (b : B) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalAdjunctionCanonicalUnitPointExterior C E hO σ ((1 : ℂ) ⊗ₜ[R] b) =
      σ (b : K) • topDetVector (originalSupportedUnitPointBasis C₀ E σ) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [originalAdjunctionCanonicalUnitPointExterior, LinearEquiv.trans_apply,
    LinearEquiv.baseChange_tmul, originalAdjunctionCanonicalUnitExterior_tmul]

local notation "qB" => originalAdjunctionCanonicalUnitPointExterior C E hO σ
local notation "qW" => originalArithmeticQuotientPointExterior C E SI hSI σ

/-- The actual scalar insertion, retaining the inverse integral pullback-unit
map. This is not defined by a desired complex insertion equation. -/
def originalAdjunctionPointScalarInsertion :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (λ[I] ⊗[ℂ] TopExterior Q[O]) ≃ₗ[ℂ] λ[O] :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (TensorProduct.congr (eI).symm (qB).symm).trans
    ((TensorProduct.AlgebraTensorModule.distribBaseChange R ℂ _ _).symm.trans
      ((((TensorProduct.congr (LinearEquiv.refl R _)
        (originalAdjunctionPullbackUnitDet C E hO).symm).trans
          (originalAdjunctionScalarInsertion C E hO)).baseChange R ℂ _ _).trans eO))

/-- The actual dual insertion, with the independently retained SI quotient. -/
def originalAdjunctionPointDualInsertion :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (λ[SO] ⊗[ℂ] TopExterior Q[SI]) ≃ₗ[ℂ] λ[SI] :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (TensorProduct.congr (eSO).symm (qW).symm).trans
    ((TensorProduct.AlgebraTensorModule.distribBaseChange R ℂ _ _).symm.trans
      (((originalAdjunctionDualInsertion C E hO).baseChange R ℂ _ _).trans eSI))

/-- The literal four-arrow complex composite. No determinant scalar or
pairing is inserted in its definition. -/
def originalAdjunctionPointStabilized :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ((λ[I] ⊗[ℂ] TopExterior Q[O]) ⊗[ℂ] TopExterior Q[SI]) ≃ₗ[ℂ] λ[I] :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
 
  (TensorProduct.congr (originalAdjunctionPointScalarInsertion C E hO σ)
    (LinearEquiv.refl ℂ _)).trans
    ((TensorProduct.congr (originalPointSerreLambda C O hO σ)
      (LinearEquiv.refl ℂ _)).trans
      ((originalAdjunctionPointDualInsertion C E hO σ).trans
        (originalPointSerreLambda C I E.cartier σ).symm))

private theorem originalAdjunction_distrib_unit_tmul
    {X Y : Type*} [AddCommGroup X] [Module R X]
    [AddCommGroup Y] [Module R Y] (x : X) (y : Y) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    (TensorProduct.AlgebraTensorModule.distribBaseChange R ℂ X Y).symm
      (((1 : ℂ) ⊗ₜ[R] x) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[R] y)) =
      (1 : ℂ) ⊗ₜ[R] (x ⊗ₜ[R] y) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  change ((1 : ℂ) • (1 : ℂ)) ⊗ₜ[R] (x ⊗ₜ[R] y) = _
  rw [one_smul]

/-- Exact conjugation of the original integral stabilized tensor. This is
the map equality to which the two actual insertion readbacks are applied. -/
theorem originalAdjunctionPointStabilized_integral
    (x : originalAdjunctionIdealLambda C E) (b : B) (v : W) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalAdjunctionPointStabilized C E hO σ
      ((eI ((1 : ℂ) ⊗ₜ[R] x) ⊗ₜ[ℂ] qB ((1 : ℂ) ⊗ₜ[R] b)) ⊗ₜ[ℂ]
        qW ((1 : ℂ) ⊗ₜ[R] v)) =
    eI (((originalAdjunctionIntegralStabilized C E hO).baseChange R ℂ _ _)
      ((1 : ℂ) ⊗ₜ[R]
        ((x ⊗ₜ[R] (originalAdjunctionPullbackUnitDet C E hO).symm b) ⊗ₜ[R] v))) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalAdjunctionPointStabilized, originalAdjunctionPointScalarInsertion,
    originalAdjunctionPointDualInsertion, originalPointSerreLambda,
    LinearEquiv.trans_apply, LinearEquiv.symm_trans_apply,
    TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.symm_apply_apply, originalAdjunction_distrib_unit_tmul,
    LinearEquiv.baseChange_tmul, TensorProduct.congr_tmul,
    LinearEquiv.baseChange_symm, originalAdjunctionIntegralStabilized_tmul]

/-- The actual canonical integral scalar acts on the original point vector.
All three integral elements remain visible for the final nonzero cancellation. -/
theorem originalAdjunctionPointStabilized_canonical
    (x : originalAdjunctionIdealLambda C E) (b : B) (v : W) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalAdjunctionPointStabilized C E hO σ
      ((eI ((1 : ℂ) ⊗ₜ[R] x) ⊗ₜ[ℂ]
        (σ (b : K) • topDetVector (originalSupportedUnitPointBasis C₀ E σ))) ⊗ₜ[ℂ]
        (σ (v : K) • topDetVector (originalSupportedCanonicalPointBasis C₀ E SI hSI σ))) =
      (σ (originalAdjunctionCanonicalScalar C E hO) * σ (b : K) * σ (v : K)) •
        eI ((1 : ℂ) ⊗ₜ[R] x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hv := originalArithmeticQuotientPointExterior_tmul C E SI hSI σ 1 v
  simp only [one_mul] at hv
  rw [← originalAdjunctionCanonicalUnitPointExterior_tmul, ← hv]
  rw [originalAdjunctionPointStabilized_integral,
    originalAdjunctionCanonicalScalar_point_stabilized]


open OriginalCompatibleExtension
local notation "H[" L "," n "]" => pointH C₀ σ (complexLine C₀ σ L) n

/-- The actual four-arrow composite on arbitrary COMPLEX cohomology frames.
These auxiliary frames are not integral bases and do not replace either
canonical quotient frame. The two official SERRE coefficients remain
separate, with the ideal coefficient in the denominator. -/
theorem originalAdjunctionPointStabilized_frame
    {i0 i1 o0 o1 : ℕ}
    (bI0 : Basis (Fin i0) ℂ H[I,0]) (bI1 : Basis (Fin i1) ℂ H[I,1])
    (bO0 : Basis (Fin o0) ℂ H[O,0]) (bO1 : Basis (Fin o1) ℂ H[O,1])
    (bSO0 : Basis (Fin o1) ℂ H[SO,0]) (bSO1 : Basis (Fin o0) ℂ H[SO,1])
    (bSI0 : Basis (Fin i1) ℂ H[SI,0]) (bSI1 : Basis (Fin i0) ℂ H[SI,1]) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    let zI :=
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  topLineVector bI0 bI1
    let zO := topLineVector bO0 bO1
    let zSO := topLineVector bSO0 bSO1
    let α := topLineCoordinate bO0 bO1
      (originalAdjunctionPointScalarInsertion C E hO σ
        (zI ⊗ₜ[ℂ] topDetVector (originalSupportedUnitPointBasis C₀ E σ)))
    let β := topLineCoordinate bSI0 bSI1
      (originalAdjunctionPointDualInsertion C E hO σ
        (zSO ⊗ₜ[ℂ] topDetVector (originalSupportedCanonicalPointBasis C₀ E SI hSI σ)))
    let sO := topLineCoordinate bSO0 bSO1 (originalPointSerreLambda C O hO σ zO)
    let sI := topLineCoordinate bSI0 bSI1 (originalPointSerreLambda C I E.cartier σ zI)
    originalAdjunctionPointStabilized C E hO σ
      ((zI ⊗ₜ[ℂ] topDetVector (originalSupportedUnitPointBasis C₀ E σ)) ⊗ₜ[ℂ]
        topDetVector (originalSupportedCanonicalPointBasis C₀ E SI hSI σ)) =
      (α * sO * β / sI) • zI := by
  dsimp only
  let zI := topLineVector bI0 bI1
  let zO := topLineVector bO0 bO1
  let zSO := topLineVector bSO0 bSO1
  let zSI := topLineVector bSI0 bSI1
  let α := topLineCoordinate bO0 bO1
    (originalAdjunctionPointScalarInsertion C E hO σ
      (zI ⊗ₜ[ℂ] topDetVector (originalSupportedUnitPointBasis C₀ E σ)))
  let β := topLineCoordinate bSI0 bSI1
    (originalAdjunctionPointDualInsertion C E hO σ
      (zSO ⊗ₜ[ℂ] topDetVector (originalSupportedCanonicalPointBasis C₀ E SI hSI σ)))
  let sO := topLineCoordinate bSO0 bSO1 (originalPointSerreLambda C O hO σ zO)
  let sI := topLineCoordinate bSI0 bSI1 (originalPointSerreLambda C I E.cartier σ zI)
  have hα : originalAdjunctionPointScalarInsertion C E hO σ
      (zI ⊗ₜ[ℂ] topDetVector (originalSupportedUnitPointBasis C₀ E σ)) = α • zO :=
    (topLineVector_spans bO0 bO1 _).symm
  have hβ : originalAdjunctionPointDualInsertion C E hO σ
      (zSO ⊗ₜ[ℂ] topDetVector (originalSupportedCanonicalPointBasis C₀ E SI hSI σ)) = β • zSI :=
    (topLineVector_spans bSI0 bSI1 _).symm
  have hsO : originalPointSerreLambda C O hO σ zO = sO • zSO :=
    (topLineVector_spans bSO0 bSO1 _).symm
  have hsI : originalPointSerreLambda C I E.cartier σ zI = sI • zSI :=
    (topLineVector_spans bSI0 bSI1 _).symm
  have hzI : zI ≠ 0 := by
    intro h
    have ht := congrArg (topLineCoordinate bI0 bI1) h
    simp only [zI, topLineCoordinate, topLineVector, LinearEquiv.trans_apply,
      LinearEquiv.symm_apply_apply, detLineCoordinate_detLineVector, map_zero] at ht
    exact one_ne_zero ht
  have hsI0 : sI ≠ 0 := by
    intro h
    rw [h, zero_smul] at hsI
    exact hzI ((originalPointSerreLambda C I E.cartier σ).map_eq_zero_iff.mp hsI)
  have hInv : (originalPointSerreLambda C I E.cartier σ).symm zSI = sI⁻¹ • zI := by
    apply (originalPointSerreLambda C I E.cartier σ).injective
    rw [LinearEquiv.apply_symm_apply, map_smul, hsI, smul_smul,
      inv_mul_cancel₀ hsI0, one_smul]
  change (originalPointSerreLambda C I E.cartier σ).symm
    (originalAdjunctionPointDualInsertion C E hO σ
      (originalPointSerreLambda C O hO σ
        (originalAdjunctionPointScalarInsertion C E hO σ
          (zI ⊗ₜ[ℂ] topDetVector (originalSupportedUnitPointBasis C₀ E σ))) ⊗ₜ[ℂ]
        topDetVector (originalSupportedCanonicalPointBasis C₀ E SI hSI σ))) = _
  rw [hα, map_smul, hsO, smul_smul, TensorProduct.smul_tmul', map_smul,
    hβ, map_smul, smul_smul, hInv, smul_smul]
  congr 1
  dsimp only [α, β, sO, sI, zI, zO, zSO]
  ring

end ArithCoh.Faltings.RiemannRochConstruction
