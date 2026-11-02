import RequestProject.BaseLinear.ProjectiveModelComparison
import FaltingsRRActualFinitePointCohomology
import FaltingsRRActualComplexConeHomData

/-! The actual comparison of two finite
models over the SAME original common Cech truncation induces the identity on
original geometric HR. This is the independent-middle receiver in arithmetic
insertion, not a supplied cohomology or determinant comparison. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory NumberField
open scoped TensorProduct nonZeroDivisors
open ArithCoh.DRR.ComplexComparison
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (L : C.X.Modules) (hL : LocallyRankOne L)
  (M N : FiniteProjectiveModel (𝓞 K) (commonCechTruncation C L))
  (σ : K →+* ℂ)
local instance : Module.Flat (𝓞 K) K := IsLocalization.flat K (𝓞 K)⁰

#eval IO.eprintln "FINITE_MODEL BEFORE originalModelH0_comparison"

private theorem originalModelH0_comparison (x : TwoTermH0 M.d) :
    actualCanonicalModelH0 C N ((projectiveModel_comparison M N).H0map x) =
      actualCanonicalModelH0 C M x := by
  have hx := LinearMap.congr_fun
    (H0map_eq_of_homotopy (projectiveModel_comparison_spec M N).some) x
  exact congrArg (commonCechTruncationH0 C L) hx

#eval IO.eprintln "FINITE_MODEL BEFORE originalModelH1_comparison"

private theorem originalModelH1_comparison (x : TwoTermH1 M.d) :
    actualCanonicalModelH1 C hL N ((projectiveModel_comparison M N).H1map x) =
      actualCanonicalModelH1 C hL M x := by
  have hx := LinearMap.congr_fun
    (H1map_eq_of_homotopy (projectiveModel_comparison_spec M N).some) x
  have hcomp := LinearMap.congr_fun
    (TwoTermHom.H1map_comp N.toC (projectiveModel_comparison M N)) x
  have hcohom : N.toC.H1map ((projectiveModel_comparison M N).H1map x) =
      M.toC.H1map x := hcomp.symm.trans hx
  change commonCechTruncationH1 C L hL
    (N.toC.H1map ((projectiveModel_comparison M N).H1map x)) =
      commonCechTruncationH1 C L hL (M.toC.H1map x)
  exact congrArg (commonCechTruncationH1 C L hL) hcohom

#eval IO.eprintln "FINITE_MODEL BEFORE originalRRFiniteModelPointH0_comparison"

/-- Same original H0 map after the actual double scalar extension. -/
theorem originalRRFiniteModelPointH0_comparison :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ x : TwoTermH0 (complexDifferential (K := K) M.d),
    originalRRFiniteModelPointH0 C L hL N σ
      ((originalComplexConeHom (K := K) (projectiveModel_comparison M N)).H0map x) =
    originalRRFiniteModelPointH0 C L hL M σ x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "FINITE_MODEL H0 EQUIVALENCE BEGIN"
    err.flush
  let e0 := originalFiniteH0BaseChange (F := ℂ) (M.d.baseChange K)
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "FINITE_MODEL H0 EQUIVALENCE RETURNED"
    err.flush
  have hsurj := e0.surjective x
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "FINITE_MODEL H0 SURJECTIVITY RETURNED"
    err.flush
  obtain ⟨x,hx⟩ := hsurj
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "FINITE_MODEL H0 WITNESS RETURNED"
    err.flush
  dsimp only [e0] at hx
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "FINITE_MODEL H0 WITNESS LOCAL ALIAS REDUCED"
    err.flush
  cases hx
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "FINITE_MODEL H0 WITNESS SUBSTITUTION RETURNED"
    err.flush
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "FINITE_MODEL H0 OUTER INDUCTION BEGIN"
    err.flush
  induction x using TensorProduct.induction_on with
  | zero =>
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "FINITE_MODEL H0 OUTER ZERO BEGIN"
      err.flush
    simp only [LinearEquiv.map_zero, LinearMap.map_zero]
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "FINITE_MODEL H0 OUTER ZERO RETURNED"
      err.flush
  | add x y hx hy =>
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "FINITE_MODEL H0 OUTER ADD BEGIN"
      err.flush
    simp only [map_add,hx,hy]
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "FINITE_MODEL H0 OUTER ADD RETURNED"
      err.flush
  | tmul z y =>
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "FINITE_MODEL H0 OUTER TMUL ENTERED"
      err.flush
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "FINITE_MODEL H0 INNER SURJECTIVITY BEGIN"
      err.flush
    let e1 := originalFiniteH0BaseChange (F := K) M.d
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "FINITE_MODEL H0 INNER EQUIVALENCE RETURNED"
      err.flush
    have hsurjInner := e1.surjective y
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "FINITE_MODEL H0 INNER SURJECTIVITY APPLICATION RETURNED"
      err.flush
    obtain ⟨y,hy⟩ := hsurjInner
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "FINITE_MODEL H0 INNER WITNESS RETURNED"
      err.flush
    dsimp only [e1] at hy
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "FINITE_MODEL H0 INNER WITNESS LOCAL ALIAS REDUCED"
      err.flush
    cases hy
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "FINITE_MODEL H0 INNER WITNESS SUBSTITUTION RETURNED"
      err.flush
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "FINITE_MODEL H0 INNER SURJECTIVITY AND SUBSTITUTION RETURNED"
      err.flush
    run_tac do
      let err ← IO.getStderr
      err.putStrLn "FINITE_MODEL H0 INNER INDUCTION BEGIN"
      err.flush
    induction y using TensorProduct.induction_on with
    | zero =>
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "FINITE_MODEL H0 INNER ZERO BEGIN"
        err.flush
      simp only [TensorProduct.tmul_zero, LinearEquiv.map_zero, LinearMap.map_zero]
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "FINITE_MODEL H0 INNER ZERO RETURNED"
        err.flush
    | add x y hx hy =>
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "FINITE_MODEL H0 INNER ADD BEGIN"
        err.flush
      simp only [TensorProduct.tmul_add,map_add,hx,hy]
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "FINITE_MODEL H0 INNER ADD RETURNED"
        err.flush
    | tmul a t =>
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "FINITE_MODEL H0 INNER TMUL ENTERED; ORIGINAL CHANGE BEGIN"
        err.flush
      change originalRRFiniteModelPointH0 C L hL N σ
        ((originalConeScalarExtensionHom (F := ℂ)
          (originalConeScalarExtensionHom (F := K) (projectiveModel_comparison M N))).H0map
          (originalFiniteH0BaseChange (M.d.baseChange K)
            (z ⊗ₜ[K] originalFiniteH0BaseChange M.d (a ⊗ₜ[𝓞 K] t)))) = _
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "FINITE_MODEL H0 ORIGINAL CHANGE RETURNED; NATURALITY READBACK CHAIN BEGIN"
        err.flush
      have hOuter := originalFiniteH0BaseChange_naturality
        (R := K) (F := ℂ) (d := M.d.baseChange K) (d' := N.d.baseChange K)
        (originalConeScalarExtensionHom (F := K) (projectiveModel_comparison M N))
        (z ⊗ₜ[K] originalFiniteH0BaseChange (F := K) M.d (a ⊗ₜ[𝓞 K] t))
      have hOuterTensor := LinearMap.baseChange_tmul
        (originalConeScalarExtensionHom (F := K) (projectiveModel_comparison M N)).H0map
        z (originalFiniteH0BaseChange (F := K) M.d (a ⊗ₜ[𝓞 K] t))
      have hOuterPure := hOuter.trans (congrArg
        (originalFiniteH0BaseChange (F := ℂ) (N.d.baseChange K)) hOuterTensor)
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "FINITE_MODEL H0 EXACT OUTER NATURALITY RETURNED"
        err.flush
      have hInner := originalFiniteH0BaseChange_naturality
        (R := 𝓞 K) (F := K) (d := M.d) (d' := N.d)
        (projectiveModel_comparison M N) (a ⊗ₜ[𝓞 K] t)
      have hInnerTensor := LinearMap.baseChange_tmul
        (projectiveModel_comparison M N).H0map a t
      have hInnerPure := hInner.trans (congrArg
        (originalFiniteH0BaseChange (F := K) N.d) hInnerTensor)
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "FINITE_MODEL H0 EXACT INNER NATURALITY RETURNED"
        err.flush
      have hCohom := hOuterPure.trans (congrArg
        (fun y : TwoTermH0 (N.d.baseChange K) =>
          originalFiniteH0BaseChange (F := ℂ) (N.d.baseChange K) (z ⊗ₜ[K] y))
        hInnerPure)
      have hPoint := congrArg (originalRRFiniteModelPointH0 C L hL N σ) hCohom
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "FINITE_MODEL H0 ORIGINAL POINT MAP NATURALITY PASTE RETURNED"
        err.flush
      have hReadN := originalRRFiniteModelPointH0_tmul C L hL N σ z a
        ((projectiveModel_comparison M N).H0map t)
      have hReadM := originalRRFiniteModelPointH0_tmul C L hL M σ z a t
      have hModel := originalModelH0_comparison (C := C) (L := L) (M := M) (N := N) t
      have hGeometry := congrArg
        (fun r => arithmeticPointH0 C σ L hL ((σ a * z) ⊗ₜ[𝓞 K] r)) hModel
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "FINITE_MODEL H0 ORIGINAL TENSOR AND MODEL READBACKS RETURNED"
        err.flush
      exact hPoint.trans (hReadN.trans (hGeometry.trans hReadM.symm))
      run_tac do
        let err ← IO.getStderr
        err.putStrLn "FINITE_MODEL H0 NATURALITY READBACK CHAIN RETURNED"
        err.flush

#eval IO.eprintln "FINITE_MODEL BEFORE originalRRFiniteModelPointH1_comparison"

/-- Same original FULL H1 map. The model's integral torsion was not removed. -/
theorem originalRRFiniteModelPointH1_comparison :
    letI : Algebra K ℂ := σ.toAlgebra
    letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
    letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    ∀ x : TwoTermH1 (complexDifferential (K := K) M.d),
    originalRRFiniteModelPointH1 C L hL N σ
      ((originalComplexConeHom (K := K) (projectiveModel_comparison M N)).H1map x) =
    originalRRFiniteModelPointH1 C L hL M σ x := by
  letI : Algebra K ℂ := σ.toAlgebra
  letI : Algebra (𝓞 K) ℂ := (σ.comp (algebraMap (𝓞 K) K)).toAlgebra
  letI : IsScalarTower (𝓞 K) K ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  intro x
  induction x using Submodule.Quotient.induction_on with
  | _ x =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [Submodule.Quotient.mk_zero,map_zero]
    | add x y hx hy => simp only [Submodule.Quotient.mk_add,map_add,hx,hy]
    | tmul z y =>
      induction y using TensorProduct.induction_on with
      | zero => simp only [TensorProduct.tmul_zero,Submodule.Quotient.mk_zero,map_zero]
      | add x y hx hy => simp only [TensorProduct.tmul_add,Submodule.Quotient.mk_add,map_add,hx,hy]
      | tmul a t =>
        simp only [TwoTermHom.H1map_mk, originalComplexConeHom,
          originalConeScalarExtensionHom, LinearMap.baseChange_tmul,
          originalRRFiniteModelPointH1_mk_tmul]
        rw [← TwoTermHom.H1map_mk, originalModelH1_comparison]

#eval IO.eprintln "FINITE_MODEL ALL FOUR DECLARATIONS RETURNED"

end ArithCoh.Faltings.RiemannRochConstruction
