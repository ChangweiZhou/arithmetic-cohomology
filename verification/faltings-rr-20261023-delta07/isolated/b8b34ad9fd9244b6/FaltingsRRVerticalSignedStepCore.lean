import FaltingsRRVerticalHeadCoherence
import FaltingsRRVerticalNativeDegreeWord
import FaltingsRRVerticalCanonicalPresentationDegree

/-! The original vertical Haar application is
parametrized by one already constructed suffix packet, so that the exact
finite06 signed-power recursion can consume it. The endpoint does not take
an independently supplied norm family, recurrence, or canonical degree. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped Classical TensorProduct
local macro "signedStepLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedStepDegree%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalGeometricDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedStepIndex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFiniteIndex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "signedStepDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (signedStepLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  (ν : ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding N) → ℝ)
  (hν : ∀ w (c : ℂ) x, ν w (c • x) = ‖c‖ * ν w x)
  (hνpos : ∀ w x, x ≠ 0 → 0 < ν w x)
local notation "Pₚ" => (signedStepLines% actualRRPrimePositive) C hregular hdim p
local notation "Iₚ" => (signedStepLines% actualRRPrimeNegative) C p
local notation "hPₚ" => (signedStepLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
local notation "hIₚ" => (signedStepLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
local notation "v" => (signedStepLines% actualRRVerticalPlace) C p hp
local notation "hx" => (signedStepLines% actualRRVerticalPlace_image) C p hp
local notation "V" => originalVerticalComponentScheme C p v hx
local notation "χO" => originalVerticalComponent_anyLine_eulerDimension C p v hx
  (SheafOfModules.unit (Scheme.ringCatSheaf (originalVerticalComponentScheme C p v hx))) (originalUnit_locallyRankOne _)
local notation "logNv" => Real.log (Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal (v)) : ℝ)
local notation "Native" => originalRegularModel_verticalPositiveTwist C hregular hdim p v hx N hN
local notation "hNative" => originalRegularModel_verticalPositiveTwist_locallyRankOne
  C hregular hdim p v hx N hN

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalSignedStep.actualRRVerticalSignedStepNorm"
  err.flush : IO Unit)


/-- This function is the pullback of the given suffix packet along the
specific original signed-factor map; it is not an extra metric parameter. -/
def actualRRVerticalSignedStepNorm (positive : Bool) (w : InfinitePlace K) :
    pointLambda C w.embedding (complexLine C w.embedding
      (sheafTensor (if positive then Pₚ else Iₚ) N)) → ℝ :=
  fun x => ν w (determinantEquiv (baseHom (complexFibreMap C w.embedding))
    (actualRRVerticalSignedFactorTailIso C hregular hdim p hp w.embedding N hN positive) x)


#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalSignedStep.actualRRVerticalSignedStepNorm_hom"
  err.flush : IO Unit)

include hν in
theorem actualRRVerticalSignedStepNorm_hom (positive : Bool)
    (w : InfinitePlace K) (c : ℂ) x :
    actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν positive w (c • x) =
      ‖c‖ * actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν positive w x := by
  dsimp only [actualRRVerticalSignedStepNorm]
  exact (congrArg (ν w)
    ((determinantEquiv (baseHom (complexFibreMap C w.embedding))
      (actualRRVerticalSignedFactorTailIso C hregular hdim p hp w.embedding N hN positive)).map_smul c x)).trans
    (hν w c _)


#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalSignedStep.actualRRVerticalSignedStepNorm_pos"
  err.flush : IO Unit)

include hνpos in
theorem actualRRVerticalSignedStepNorm_pos (positive : Bool)
    (w : InfinitePlace K) x (hnonzero : x ≠ 0) :
    0 < actualRRVerticalSignedStepNorm C hregular hdim p hp N hN ν positive w x :=
  hνpos w _ ((LinearEquiv.map_ne_zero_iff _).mpr hnonzero)


#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalSignedStep.verticalNativePacket_increment"
  err.flush : IO Unit)

include hν hνpos in
/-- Same actual native-row finite/cardinal/Euler application as the original
fixed-tail theorem, with the suffix packet abstracted only for recursion. -/
private theorem verticalNativePacket_increment :
    (signedStepDensity% originalPointNormHaarChi) C Native hNative
      (originalVerticalHaarTransportedNorm C hregular hdim p v hx N hN ν) -
    (signedStepDensity% originalPointNormHaarChi) C N hN ν =
      ((actualRRNativeRestrictionDegree C p hp Native hNative : ℝ) + (χO : ℝ)) * logNv := by
  have hchi := originalVerticalHaarChi_transported C hregular hdim p v hx N hN ν hν hνpos
  let i := originalVerticalComponentImmersion C p v hx
  let L := (Scheme.Modules.pullback i).obj Native
  let hL := pullback_locallyRankOne i Native hNative
  let piV := originalVerticalComponentToResidueField C p v hx
  have hcard (q : ℕ) :
      Nat.card ((signedStepIndex% verticalQ) C hregular hdim p v hx N hN q) =
        Nat.card (HR (baseHom piV) L q) := by
    letI : IsClosedImmersion i := originalVerticalComponent_isClosedImmersion C p v hx
    exact Nat.card_congr
      (ArithCoh.ClosedImmersion.closedImmersion_sheafH_overBase_linearEquiv i L q C.f).toEquiv
  rw [hcard 0, hcard 1] at hchi
  have hlog := originalVerticalComponent_anyLine_logEuler_absNorm C p v hx L hL
  have hd := (signedStepDegree% actualRRNativeLineDegree_euler) C p hp L hL
  have hdR : (originalVerticalComponent_anyLine_eulerDimension C p v hx L hL : ℝ) =
      (actualRRNativeRestrictionDegree C p hp Native hNative : ℝ) + (χO : ℝ) := by
    exact_mod_cast (sub_eq_iff_eq_add.mp hd)
  have hlog' : Real.log (Nat.card (HR (baseHom piV) L 0) : ℝ) -
      Real.log (Nat.card (HR (baseHom piV) L 1) : ℝ) =
      (originalVerticalComponent_anyLine_eulerDimension C p v hx L hL : ℝ) * logNv := by
    simpa only [originalVerticalComponent_anyLine_eulerDimension, Int.cast_sub,
      Int.cast_natCast] using hlog
  exact hchi.trans (hlog'.trans (congrArg (fun t : ℝ => t * logNv) hdR))



end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let names : List Lean.Name := [
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalSignedStepNorm,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalSignedStepNorm_hom,
    ``ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalSignedStepNorm_pos,
    Lean.mkPrivateNameCore `FaltingsRRVerticalSignedStepCore `ArithCoh.Faltings.RiemannRochConstruction.verticalNativePacket_increment]
  for name in names do
    let id := Lean.mkIdent name
    Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
#eval IO.eprintln "ORIGINAL SIGNED NORM / NATIVE CARDINALITY PREFIX COMPLETE"
