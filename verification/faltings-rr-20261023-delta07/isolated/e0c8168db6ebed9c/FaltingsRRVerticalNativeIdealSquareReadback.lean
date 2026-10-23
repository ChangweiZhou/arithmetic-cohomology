import FaltingsRRVerticalNativeIdealHomReadback

/-! The actual native vertical insertion, followed by the existing fixed
positive tensor/unit comparison on the complex fibre. This is only the
original sheaf-arrow application, not a norm or full RR increment claim. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Opposite
open TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Faltings.Calculus
open ArithCoh.Geom ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open scoped TensorProduct
local macro "actualLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "nativePairing%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeInversePairing
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalUnit%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalComplexUnit
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "unitCore%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeUnitArrowCore
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "matePrecomp%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeMatePrecompSection
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "negativeData%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeNegativeUnitDataApplication
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "negativePrevious%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeNegativeUnitMateApplication
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "nativePrefix%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeFixedIdealPrefix
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "nativeInclusion%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeFixedIdealInclusion
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "idealHomReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeIdealHomReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

local macro "idealSquareReadback%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeIdealSquareReadback
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))

namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)

#eval IO.eprintln "BEGIN verticalNativeFixedIdealIso_inclusion_readback"

/-- Apply the accepted original inclusion square through the proof-witness
readback. The result names the same public original iso, with no new premise. -/
private def verticalNativeFixedIdealIso_inclusion_readback :=
  (idealHomReadback% mapEquality_compose)
    (fun m : immersionIdealSheaf ((nativePrefix% nativeIota) C p hp) ⟶ (actualLines% actualRRPrimeNegative) C p =>
      m ≫ immersionIdealInclusion ((nativePrefix% fixedIota) C p))
    ((idealHomReadback% verticalNativeFixedIdealIso_hom_readback) C p hp)
    (verticalNativeFixedIdealIso_inclusion C p hp)

#eval IO.eprintln "BODY COMPLETE verticalNativeFixedIdealIso_inclusion_readback"

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.verticalNativeFixedIdealIso_inclusion_readback

open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeFixedIdealIso_inclusion_readback] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "AUDIT COMPLETE FaltingsRRVerticalNativeIdealSquareReadback"
