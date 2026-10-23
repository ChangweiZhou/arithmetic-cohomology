import FaltingsRRVerticalArithmeticAugmentation

/- Exact304 terminal continuation, unchanged data/theorem plus stage diagnostics only. -/
set_option stderrAsMessages false
set_option Elab.async false
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.SerreLambda ArithCoh.Faltings.ActualRR ArithCoh.TwistGeneration
namespace ArithCoh.Faltings.RiemannRochConstruction



/-- Injectivity transported through the already given pointwise naturality equation.
This is ordinary function composition; no geometric or numerical premise is added. -/
private theorem actualInjectiveOfNaturality
    {A B A' B' : Type*} (u : A → B) (v : A' → B')
    (e : A → A') (e' : B → B') (he : Function.Injective e)
    (hv : Function.Injective v) (h : ∀ x, e' (u x) = v (e x)) :
    Function.Injective u :=
  fun x y hxy => he (hv ((h x).symm.trans ((congrArg e' hxy).trans (h y))))

section ArithmeticIndexSwap
variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) {L L' : C.X.Modules}
  (hL : LocallyRankOne L) (hL' : LocallyRankOne L') (f : L ⟶ L')

abbrev actualArithmeticH0Cokernel :=
  HR (baseHom C.f) L' 0 ⧸ LinearMap.range (cohomologyLinearMap (baseHom C.f) f 0)
abbrev actualArithmeticH1FreeCokernel :=
  (HR (baseHom C.f) L' 1 ⧸ Submodule.torsion (𝓞 K) (HR (baseHom C.f) L' 1)) ⧸
    LinearMap.range (actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) f 1))

#eval IO.eprintln "BEGIN actual arithmetic image-index theorem declaration"

/-- Geometric ambient Serre duality swaps the two ACTUAL arithmetic image
indices, for the original f and its original contravariant target map.
The finite/injective assumptions are discharged for native Cartier f below
from the existing six-term row, not assumed as numerical index equations. -/
theorem actualArithmeticSerre_image_indices
    (hf0 : Function.Injective (cohomologyLinearMap (baseHom C.f) f 0))
    (hf1 : Function.Injective (actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) f 1)))
    [Finite (actualArithmeticH0Cokernel C f)]
    [Finite (actualArithmeticH1FreeCokernel C f)] :
    Nat.card (actualArithmeticH0Cokernel C (arithmeticSerreTargetMap C hL hL' f)) =
        Nat.card (actualArithmeticH1FreeCokernel C f) ∧
    Nat.card (actualArithmeticH1FreeCokernel C (arithmeticSerreTargetMap C hL hL' f)) =
        Nat.card (actualArithmeticH0Cokernel C f) := by
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "INDEX PROOF ENTERED"
    err.flush
  let C0 := C.toProjectiveFlatRelativeCurve
  let S := arithmeticSerreTarget C L hL
  let S' := arithmeticSerreTarget C L' hL'
  let hS := arithmeticSerreTarget_locallyRankOne C L hL
  let hS' := arithmeticSerreTarget_locallyRankOne C L' hL'
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "INDEX NATIVE LINE BINDINGS COMPLETE"
    err.flush
  let M := commonCechFiniteModel C0 L hL
  let M' := commonCechFiniteModel C0 L' hL'
  let N := commonCechFiniteModel C0 S hS
  let N' := commonCechFiniteModel C0 S' hS'
  let F := commonCechSourceModelMap C0 f M M'
  let g := arithmeticSerreTargetMap C hL hL' f
  let G := arithmeticSerreTargetModelMap C L L' hL hL' f N N'
  let a := arithmeticSerreGeometricModelTrace C L hL M N
  let b := arithmeticSerreGeometricModelTrace C L' hL' M' N'
  have ha := arithmeticSerreGeometricModelTrace_isQuasiIso C L hL M N
  have hb := arithmeticSerreGeometricModelTrace_isQuasiIso C L' hL' M' N'
  let H := (arithmeticSerreGeometricModelTrace_naturality C L L' hL hL' f M M' N N').some
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "INDEX MODEL TRACE BINDINGS COMPLETE"
    err.flush
  let eF0 := actualCanonicalModelH0CokernelEquiv C0 f M M'
  let eF1 := actualCanonicalModelH1FreeCokernelEquiv C0 hL hL' f M M'
  let eG0 := actualCanonicalModelH0CokernelEquiv C0 g N' N
  let eG1 := actualCanonicalModelH1FreeCokernelEquiv C0 hS' hS g N' N
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "INDEX COKERNEL EQUIVALENCES COMPLETE"
    err.flush
  letI : Finite (TwoTermH0 M'.d ⧸ LinearMap.range F.H0map) :=
    Finite.of_injective eF0 eF0.injective
  letI : Finite (integralH1Free M'.d ⧸ LinearMap.range (actualTorsionFreeMap F.H1map)) :=
    Finite.of_injective eF1 eF1.injective
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "INDEX FINITE INSTANCES COMPLETE"
    err.flush
  have hF0 : Function.Injective F.H0map := by
    intro x y h
    apply (actualCanonicalModelH0 C0 M).injective
    apply hf0
    rw [← actualCanonicalModelH0_naturality C0 f M M' x,
      ← actualCanonicalModelH0_naturality C0 f M M' y, h]
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "INDEX H0 INJECTIVITY COMPLETE"
    err.flush
  let eM1 := actualCanonicalModelH1Free C0 hL M
  let eM1' := actualCanonicalModelH1Free C0 hL' M'
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "INDEX FREE H1 EQUIVALENCES COMPLETE"
    err.flush
  have hF1 : Function.Injective (actualTorsionFreeMap F.H1map) :=
    actualInjectiveOfNaturality
      (actualTorsionFreeMap F.H1map)
      (actualTorsionFreeMap (cohomologyLinearMap (baseHom C.f) f 1))
      eM1 eM1' eM1.injective hf1
      (actualCanonicalModelH1Free_naturality C0 hL hL' f M M')
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "INDEX H1 INJECTIVITY COMPLETE"
    err.flush
  constructor
  · run_tac do
      let err ← IO.getStderr
      err.putStrLn "INDEX H0 CARDINALITY CALL"
      err.flush
    exact (Nat.card_congr eG0.toEquiv).symm.trans
      ((actualTraceH0_index_eq_H1Free F G a b ha hb H hF1).trans
        (Nat.card_congr eF1.toEquiv))
  · run_tac do
      let err ← IO.getStderr
      err.putStrLn "INDEX H1 CARDINALITY CALL"
      err.flush
    exact (Nat.card_congr eG1.toEquiv).symm.trans
      ((actualTraceH1Free_index_eq_H0 F G a b ha hb H hF0).trans
        (Nat.card_congr eF0.toEquiv))

end ArithmeticIndexSwap
end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.actualArithmeticSerre_image_indices
#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualArithmeticSerre_image_indices

#eval IO.eprintln "ARITHMETIC INDEX FILE COMPLETE"
