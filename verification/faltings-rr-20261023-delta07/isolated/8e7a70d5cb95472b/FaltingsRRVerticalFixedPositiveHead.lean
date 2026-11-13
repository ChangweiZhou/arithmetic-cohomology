import FaltingsRRVerticalFixedPositiveNormNative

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
local macro "fixedPositiveNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFixedPositiveNormNative
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "fixedPositivePaste%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalNativeIdealHomReadback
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
  err.putStrLn "BEGIN FaltingsRRVerticalFixedPositiveHead.actualRRVerticalFixedPositiveHeadHaarChi_increment"
  err.flush : IO Unit)


/-- The accepted native χ increment now on the specific fixed positive
arithmetic tensor carrier. Its restriction degree remains the independently
constructed native degree of that same upper line. -/
theorem actualRRVerticalFixedPositiveHeadHaarChi_increment :
    (fixedHeadDensity% originalPointNormHaarChi) C Fixed hFixed
        (actualRRVerticalFixedPositiveHeadNorm C hregular hdim hSmooth P A hConnected
          ν0 hν0Hom hν0Pos d ps p hp) -
      (fixedHeadDensity% originalPointNormHaarChi) C Tail hTail νTail =
      (((fixedHeadDegree% actualRRNativeLineDegree) C p hp
          ((Scheme.Modules.pullback (originalVerticalComponentImmersion C p v hx)).obj Native)
          (pullback_locallyRankOne (originalVerticalComponentImmersion C p v hx)
            Native hNative) : ℝ) +
        (originalVerticalComponent_anyLine_eulerDimension C p v hx
          (SheafOfModules.unit (originalVerticalComponentScheme C p v hx).ringCatSheaf)
          (originalUnit_locallyRankOne _) : ℝ)) *
        Real.log (Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal (v)) : ℝ) := by
  let ν := actualRRVerticalFixedPositiveHeadNorm C hregular hdim hSmooth P A hConnected
    ν0 hν0Hom hν0Pos d ps p hp
  have hν : ∀ w (c : ℂ) x, ν w (c • x) = ‖c‖ * ν w x := by
    intro w c x
    exact (FiniteSignedNormCore.actualRRPullNorm C w.embedding
      (M := complexLine C w.embedding Fixed)
      (N := complexLine C w.embedding Tail)
      (determinantEquiv (baseHom (complexFibreMap C w.embedding))
        (verticalFixedPositiveTensorComplexIso C hregular hdim p hp Tail hTail w.embedding))
      (η w)).property.1 c x
  have hνpos : ∀ w x, x ≠ 0 → 0 < ν w x := by
    intro w x hnonzero
    exact (η w).property.2 _ ((LinearEquiv.map_ne_zero_iff _).mpr hnonzero)
  have h := originalPointNormHaarChi_arithmeticIso C Native Fixed hNative hFixed J ν hν hνpos
  dsimp only [ν] at h
  have hnorm := (fixedPositiveNorm% actualRRVerticalFixedPositiveHeadNorm_native)
    C hregular hdim hSmooth P A hConnected ν0 hν0Hom hν0Pos d ps p hp
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "FIXED POSITIVE CHI: original norm equality bound"
    err.flush
  have hchi := (fixedPositivePaste% mapEquality_compose)
    ((fixedHeadDensity% originalPointNormHaarChi) C Native hNative) hnorm.symm h
  run_tac do
    let err ← IO.getStderr
    err.putStrLn "FIXED POSITIVE CHI: original Haar transport pasted"
    err.flush
  exact (congrArg (fun value : ℝ => value -
    (fixedHeadDensity% originalPointNormHaarChi) C Tail hTail νTail) hchi.symm).trans
      (actualRRVerticalNativeHeadHaarChi_increment C hregular hdim hSmooth P A hConnected
        ν0 hν0Hom hν0Pos d ps p hp)

end FixedTail
end ArithCoh.Faltings.RiemannRochConstruction

#eval IO.eprintln "FIXED POSITIVE ACTUAL HAAR CHI DECLARATION COMPLETE"

open Lean Elab Command
run_cmd do
  let names : List Lean.Name := [
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalFixedPositiveHeadHaarChi_increment]
  for name in names do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
