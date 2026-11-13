import FaltingsRRVerticalNativeGeneratorPairingCoordinates

/- Exact293 cancellation/pasting successor. -/
set_option stderrAsMessages false
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Geom ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open scoped TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "nativePairing%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeInversePairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
local macro "primeInverse%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimeInverseEvaluation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
namespace ArithCoh.Faltings.RiemannRochConstruction

/-- The existing sheaf-isomorphism cancellation law, elaborated before the
concrete native and fixed frames are substituted. -/
private theorem generatorPairing_cancel {X : Scheme} {M N : X.Modules}
    (e : M ≅ N) (W : X.Opens) (s : Γ(M, W)) :
    e.inv.app W (e.hom.app W s) = s :=
  congrArg (fun t => t.app W s) e.hom_inv_id

/-- Paste the already-existing evaluation and coordinate equalities through
an already-proved equality of sections. This supplies no new geometric premise. -/
private theorem generatorPairing_paste {A B : Sort*} {f : A → B}
    {s t : A} {a b : B} (hst : s = t) (ha : a = f s) (hb : f t = b) : a = b :=
  ha.trans ((congrArg f hst).trans hb)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N)

variable (x : C.X) (W : C.X.Opens)
  (hWN : W ≤ ((nativePairing% cNative) C hregular hdim p hp N hN).U x)
  (hWF : W ≤ ((nativePairing% cFixed) C hregular hdim p).U x)
#eval IO.eprintln "BEGIN verticalNativeFixedInverse_generator_pairing"

/-- The same original fixed evaluation, now with its scalar read back. -/
def verticalNativeFixedInverse_generator_pairing := by
  let c := (nativePairing% cNative) C hregular hdim p hp N hN
  let J := verticalNativeFixedIdealIso C p hp
  let g := ((c.B x).e W hWN).symm 1
  let q := (chartSections (cocycleInv c.cocG) x hWN).symm 1
  have hJ := generatorPairing_cancel J W g
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "PAIRING: existing inverse cancellation bound"
    err.flush
  have hEval := verticalNativeGeneratorEvaluation C hregular hdim p hp N hN x W hWN hWF
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "PAIRING: original generator evaluation bound"
    err.flush
  have hNative := verticalNativeGeneratorPairing_native C hregular hdim p hp N hN x W hWN
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "PAIRING: accepted native coordinate equality bound"
    err.flush
  exact generatorPairing_paste
    (f := fun z => (inverseLineSectionPairing c.U c.B c.iSup_eq_top).app W z
      ((verticalNativeSameFrameInverseIso C hregular hdim p hp N hN).hom.app W q))
    hJ hEval hNative


#eval IO.eprintln "BODY COMPLETE verticalNativeFixedInverse_generator_pairing"

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.verticalNativeFixedInverse_generator_pairing

open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeGeneratorPairing_native,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeFixedInverse_generator_pairing] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"

#eval IO.eprintln "AUDIT COMPLETE FaltingsRRVerticalNativeGeneratorPairing"
