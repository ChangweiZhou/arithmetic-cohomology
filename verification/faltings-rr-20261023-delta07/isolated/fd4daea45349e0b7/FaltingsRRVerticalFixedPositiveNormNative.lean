import FaltingsRRVerticalFixedPositiveNormEvaluation

/-! The native positive row is read on its exact
fixed arithmetic tensor carrier. This is one signed-factor head, not yet the
whole integer-power/associator recursion and not a canonical intersection
correction. No norm on a nonzero divisor is supplied. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.OriginalTensorPullbackNormalization
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open ArithCoh.FiniteHermitian
open scoped TensorProduct Classical
local macro "fixedHeadLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "fixedHeadFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "fixedHeadPacket%" : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFixedHeadIncrement
    `ArithCoh.Faltings.RiemannRochConstruction.verticalHeadTailPacket)
local macro "fixedHeadDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "fixedHeadDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "fixedPositiveCore%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFixedPositiveHeadCore
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction

section FixedTail
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "Prime" => (fixedHeadLines% actualRRPrime) C

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedPositiveHead.(w"
  err.flush : IO Unit)

local instance (w : InfinitePlace K) : TopologicalSpace (ComplexRationalPoint C w.embedding) :=
  complexRationalPointTopology C w.embedding
variable
  (P : ∀ w : InfinitePlace K, ComplexFibreFiniteFramePartition C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ∀ w : InfinitePlace K, ComplexFibreSmoothAreaDensity C w.embedding hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : ∀ w : InfinitePlace K, PreconnectedSpace (ComplexRationalPoint C w.embedding))
  (ν0 : ∀ w : InfinitePlace K,
    pointLambda C w.embedding (complexLine C w.embedding
      (SheafOfModules.unit C.X.ringCatSheaf)) → ℝ)
  (hν0Hom : ∀ w (c : ℂ) x, ν0 w (c • x) = ‖c‖ * ν0 w x)
  (hν0Pos : ∀ w x, x ≠ 0 → 0 < ν0 w x)
  (d : ((fixedHeadLines% actualRRPrime) C) →₀ ℤ) (ps : List ((fixedHeadLines% actualRRPrime) C)) (p : ((fixedHeadLines% actualRRPrime) C)) (hp : (C.f p.1).asIdeal ≠ ⊥)
local notation "Tail" => (fixedHeadLines% actualRRFiniteSheafList) C hregular hdim d ps
local notation "hTail" => (fixedHeadLines% actualRRFiniteSheafList_locallyRankOne) C hregular hdim d ps
local notation "Pₚ" => (fixedHeadLines% actualRRPrimePositive) C hregular hdim p
local notation "hPₚ" => (fixedHeadLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
local notation "Fixed" => sheafTensor (Pₚ) Tail
local notation "hFixed" => sheafTensor_locallyRankOne (Pₚ) Tail (hPₚ) hTail
local notation "v" => (fixedHeadLines% actualRRVerticalPlace) C p hp
local notation "hx" => (fixedHeadLines% actualRRVerticalPlace_image) C p hp
local notation "Native" => originalRegularModel_verticalPositiveTwist C hregular hdim p v hx Tail hTail
local notation "hNative" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim p v hx Tail hTail
local notation "J" => verticalNativeFixedPositiveTwistIso C hregular hdim p hp Tail hTail
local notation "η" w:arg => fixedHeadPacket% C hregular hdim hSmooth P A hConnected
  ν0 hν0Hom hν0Pos d ps w
local notation "νTail" => fun w : InfinitePlace K => Subtype.val (η w)

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedPositiveHead.(w"
  err.flush : IO Unit)

local instance (w : InfinitePlace K) (q : ℕ) :
    FiniteDimensional ℂ (pointH C w.embedding (complexLine C w.embedding Native) q) :=
  complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding Native)
    (pullback_locallyRankOne (complexFibreι C w.embedding) Native hNative) q

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalFixedPositiveHead.actualRRVerticalFixedPositiveHeadNorm_native"
  err.flush : IO Unit)


private theorem actualRRVerticalFixedPositiveHeadNorm_native :
    (fun (w : InfinitePlace K) x =>
      actualRRVerticalFixedPositiveHeadNorm C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos d ps p hp w
        (determinantEquiv (baseHom (complexFibreMap C w.embedding))
          ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso J) x)) =
      actualRRVerticalNativeHeadNorm C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos d ps p hp := by
  funext w x
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "FIXED POSITIVE NORM NATIVE: pointwise goal formed"
    err.flush
  letI : FiniteDimensional ℂ (HR (baseHom (complexFibreMap C w.embedding))
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).obj Native) 0) :=
    complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding Native)
      (pullback_locallyRankOne (complexFibreι C w.embedding) Native hNative) 0
  letI : FiniteDimensional ℂ (HR (baseHom (complexFibreMap C w.embedding))
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).obj Native) 1) :=
    complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding Native)
      (pullback_locallyRankOne (complexFibreι C w.embedding) Native hNative) 1
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "FIXED POSITIVE NORM NATIVE: before abstract original evaluation"
    err.flush
  exact fixedPositiveNormEvaluation_of_factorization
    (X := complexFibre C w.embedding)
    (L := (Scheme.Modules.pullback (complexFibreι C w.embedding)).obj Native)
    (M := (Scheme.Modules.pullback (complexFibreι C w.embedding)).obj Fixed)
    (N := (Scheme.Modules.pullback (complexFibreι C w.embedding)).obj Tail)
    (baseHom (complexFibreMap C w.embedding))
    (verticalNativePositiveComplexIso C hregular hdim p hp Tail hTail w.embedding)
    ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso J)
    (verticalFixedPositiveTensorComplexIso C hregular hdim p hp Tail hTail w.embedding)
    ((fixedPositiveCore% verticalNativeFixed_unit_factorization)
      C hregular hdim p hp Tail hTail w.embedding)
    (νTail w) x



end FixedTail
end ArithCoh.Faltings.RiemannRochConstruction
#eval IO.eprintln "FIXED POSITIVE NORM NATIVE DECLARATION COMPLETE"

open Lean Elab Command
run_cmd do
  let names : List Lean.Name := [
    Lean.mkPrivateNameCore `FaltingsRRVerticalFixedPositiveNormNative `ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalFixedPositiveHeadNorm_native]
  for name in names do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
