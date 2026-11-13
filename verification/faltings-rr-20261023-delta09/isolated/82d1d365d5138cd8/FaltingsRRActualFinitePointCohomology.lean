import FaltingsRRActualFiniteCohomologyBaseChange
import FaltingsRRActualCanonicalModelCore
import FaltingsRiemannRochBaseChange

/-! PRIVATE SOURCE ASSEMBLY. Compose the existing actual finite
model augmentation, canonical scalar-extension maps, and original complex
fibre HR maps. No cohomology identification or rank is supplied by a caller. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct nonZeroDivisors
open ArithCoh.Archimedean
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (M : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
  (σ : K →+* ℂ)
local instance : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰

#eval IO.eprintln "FINITE_POINT before originalRRFiniteModelPointH0"

/-- Actual finite-model H0 to the original complex sheaf H0. -/
def originalRRFiniteModelPointH0 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermH0 ((M.d.baseChange K).baseChange ℂ) ≃ₗ[ℂ]
      HR (baseHom (complexFibreMap C σ)) (complexLine C σ L) 0 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact
    (originalFiniteH0BaseChange (F := ℂ) (M.d.baseChange K)).symm.trans
      (((originalFiniteH0BaseChange (F := K) M.d).symm.baseChange K ℂ _ _).trans
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ _).trans
          (((actualCanonicalModelH0 C M).baseChange (𝓞 K) ℂ _ _).trans
            (arithmeticPointH0 C σ L hL))))

#eval IO.eprintln "FINITE_POINT before originalRRFiniteModelPointH1"

/-- Actual finite-model FULL H1 to the original complex sheaf H1. Integral
torsion is retained until scalar extension, never removed from the model. -/
def originalRRFiniteModelPointH1 :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    TwoTermH1 ((M.d.baseChange K).baseChange ℂ) ≃ₗ[ℂ]
      HR (baseHom (complexFibreMap C σ)) (complexLine C σ L) 1 := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact
    (originalFiniteH1BaseChange (F := ℂ) (M.d.baseChange K)).trans
      (((originalFiniteH1BaseChange (F := K) M.d).baseChange K ℂ _ _).trans
        ((TensorProduct.AlgebraTensorModule.cancelBaseChange (𝓞 K) K ℂ ℂ _).trans
          (((actualCanonicalModelH1 C hL M).baseChange (𝓞 K) ℂ _ _).trans
            (arithmeticPointH1 C σ L hL))))

#eval IO.eprintln "FINITE_POINT before originalRRFiniteModelPointH0_tmul"

@[simp] theorem originalRRFiniteModelPointH0_tmul
    (z : ℂ) (a : K) (x : TwoTermH0 M.d) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalRRFiniteModelPointH0 C L hL M σ
      (originalFiniteH0BaseChange (F := ℂ) (M.d.baseChange K)
        (z ⊗ₜ[K] (originalFiniteH0BaseChange (F := K) M.d (a ⊗ₜ[𝓞 K] x)))) =
      arithmeticPointH0 C σ L hL
        ((σ a * z) ⊗ₜ[𝓞 K] actualCanonicalModelH0 C M x) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalRRFiniteModelPointH0, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, LinearEquiv.baseChange_tmul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    Algebra.smul_def]
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "FINITE_POINT H0 scalar closure BEGIN"
    err.flush
  have hscalar : algebraMap K ℂ a = σ a := rfl
  have hpoint := congrArg
    (fun c : ℂ => arithmeticPointH0 C σ L hL
      ((c * z) ⊗ₜ[𝓞 K] actualCanonicalModelH0 C M x)) hscalar
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "FINITE_POINT H0 scalar closure FORMED"
    err.flush
  exact hpoint

#eval IO.eprintln "FINITE_POINT H0_tmul DECLARATION RETURNED"
#eval IO.eprintln "FINITE_POINT before originalRRFiniteModelPointH1_mk_tmul"

@[simp] theorem originalRRFiniteModelPointH1_mk_tmul
    (z : ℂ) (a : K) (x : M.P1) :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    originalRRFiniteModelPointH1 C L hL M σ
      (Submodule.Quotient.mk (z ⊗ₜ[K] (a ⊗ₜ[𝓞 K] x))) =
      arithmeticPointH1 C σ L hL
        ((σ a * z) ⊗ₜ[𝓞 K]
          actualCanonicalModelH1 C hL M (Submodule.Quotient.mk x)) := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  simp only [originalRRFiniteModelPointH1, LinearEquiv.trans_apply,
    originalFiniteH1BaseChange_mk_tmul, LinearEquiv.baseChange_tmul,
    TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
    Algebra.smul_def]
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "FINITE_POINT H1 scalar closure BEGIN"
    err.flush
  have hscalar : algebraMap K ℂ a = σ a := rfl
  have hpoint := congrArg
    (fun c : ℂ => arithmeticPointH1 C σ L hL
      ((c * z) ⊗ₜ[𝓞 K]
        actualCanonicalModelH1 C hL M (Submodule.Quotient.mk x))) hscalar
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "FINITE_POINT H1 scalar closure FORMED"
    err.flush
  exact hpoint

#eval IO.eprintln "FINITE_POINT H1_mk_tmul DECLARATION RETURNED"

end ArithCoh.Faltings.RiemannRochConstruction
