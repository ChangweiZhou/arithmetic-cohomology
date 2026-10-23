import FaltingsRRVerticalNativeNegativeUnitMateApplication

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

private theorem proofWitnessPair_output {P Q : Prop} {D : Sort*}
    (F : P → Q → D) (p p' : P) (q q' : Q) : F p q = F p' q' := by
  have hp : p = p' := Subsingleton.elim _ _
  have hq : q = q' := Subsingleton.elim _ _
  cases hp
  cases hq
  rfl

private theorem mapEquality_compose {A B : Sort*} (f : A → B)
    {x y : A} {z : B} (h : x = y) (hy : f y = z) : f x = z :=
  (congrArg f h).trans hy

#eval IO.eprintln "READBACK: abstract proof-argument equality and pasting complete"

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (p : (actualLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)

#eval IO.eprintln "BEGIN verticalNativeFixedIdealIso_hom_readback"

/-- The public original iso and the original inclusion receiver use the same
three-factor constructor. Only its two closed-immersion Prop witnesses differ. -/
private theorem verticalNativeFixedIdealIso_hom_readback :
    (verticalNativeFixedIdealIso C p hp).hom =
    ((@originalClosedImmersion_idealModulesIso _ _ ((nativePrefix% nativeIota) C p hp) ((nativeInclusion% nativeOriginalClosedImmersion) C p hp)) ≪≫
      eqToIso (congrArg (fun I : C.X.IdealSheafData => I.toModules) ((nativePrefix% nativeFixedKernel_eq) C p hp)) ≪≫
      (@originalClosedImmersion_idealModulesIso _ _ ((nativePrefix% fixedIota) C p) ((nativeInclusion% fixedOriginalClosedImmersion) C p)).symm).hom := by
  exact proofWitnessPair_output
    (fun (hi : IsClosedImmersion ((nativePrefix% nativeIota) C p hp)) (hj : IsClosedImmersion ((nativePrefix% fixedIota) C p)) =>
      ((@originalClosedImmersion_idealModulesIso _ _ ((nativePrefix% nativeIota) C p hp) hi) ≪≫
      eqToIso (congrArg (fun I : C.X.IdealSheafData => I.toModules) ((nativePrefix% nativeFixedKernel_eq) C p hp)) ≪≫
      (@originalClosedImmersion_idealModulesIso _ _ ((nativePrefix% fixedIota) C p) hj).symm).hom)
    (originalVerticalComponent_isClosedImmersion C p
      ((actualLines% actualRRVerticalPlace) C p hp)
      ((actualLines% actualRRVerticalPlace_image) C p hp)) ((nativeInclusion% nativeOriginalClosedImmersion) C p hp)
    ((actualLines% actualRRPrimeImmersion_isClosedImmersion) C p) ((nativeInclusion% fixedOriginalClosedImmersion) C p)

#eval IO.eprintln "BODY COMPLETE verticalNativeFixedIdealIso_hom_readback"

end ArithCoh.Faltings.RiemannRochConstruction

#check @ArithCoh.Faltings.RiemannRochConstruction.proofWitnessPair_output
#check @ArithCoh.Faltings.RiemannRochConstruction.mapEquality_compose
#check @ArithCoh.Faltings.RiemannRochConstruction.verticalNativeFixedIdealIso_hom_readback

open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RiemannRochConstruction.proofWitnessPair_output,
      ``ArithCoh.Faltings.RiemannRochConstruction.mapEquality_compose,
      ``ArithCoh.Faltings.RiemannRochConstruction.verticalNativeFixedIdealIso_hom_readback] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "AUDIT COMPLETE FaltingsRRVerticalNativeIdealHomReadback"
