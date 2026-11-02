import RequestProject.Faltings.Calculus.OriginalVerticalComponentPositiveSections
import FaltingsRRActualRestrictionGreenFrame
import FaltingsRRActualIntersection
import FaltingsRRActualPrimePositiveCancellation
import RequestProject.Faltings.OriginalSupportedQuotientHaarDeterminant
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Pi

/-! Actual canonical section and its retained restriction-frame
matrices. No map, metric, section, or degree equation is an input.
The final restricted norm/intersection theorem is not claimed by this file. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option stderrAsMessages false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Module Opposite
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Archimedean
open ArithCoh.DRR ArithCoh.DRR.Divisor ArithCoh.SerreLambda
open ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped Classical BigOperators TensorProduct nonZeroDivisors
local macro "restrictionLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "restrictionCancel%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualPrimePositiveCancellation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "restrictionGreen%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedPointGreenNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
local notation "Prime" => (restrictionLines% actualRRPrime) C
local notation "One" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Pq[" q "]" => (restrictionLines% actualRRPrimePositive) C hregular hdim q

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN singleton actualRRPrimeSingletonWordIso"
  err.flush

/-- The singleton word retains BOTH unit factors from the original power/list
recursions. This is equality transport only, not a new divisor-line iso. -/
private def actualRRPrimeSingletonWordIso (q : Prime) :
    (restrictionLines% actualRRDivisorSheaf) C hregular hdim
        (finitePrime Prime (InfinitePlace K) q) ≅
      sheafTensor (sheafTensor Pq[q] One) One :=
  eqToIso (by
    run_tac
      let id0 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
        `ArithCoh.Faltings.RiemannRochConstruction.actualRRDivisorSheaf)
      let id1 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
        `ArithCoh.Faltings.RiemannRochConstruction.actualRRFiniteSheafList)
      let id2 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
        `ArithCoh.Faltings.RiemannRochConstruction.actualRRIntegerPrimeSheaf)
      let id3 := Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
        `ArithCoh.Faltings.RiemannRochConstruction.actualRRPrimePower)
      Lean.Elab.Tactic.evalTactic (← `(tactic|
        simp [$id0:ident,
          $id1:ident,
          $id2:ident,
          $id3:ident, finitePrime, includeFinite,
          Finsupp.support_single_ne_zero, Finset.toList_singleton])))

#eval do
  let err ← IO.getStderr
  err.putStrLn "BEGIN singleton actualRRPrimeSingletonCanonicalSection"
  err.flush

/-- The canonical positive section is the ORIGINAL insertion arrow after the
already proved positive cancellation, then the exact singleton-word unit map. -/
private def actualRRPrimeSingletonCanonicalSection (q : Prime) :
    One ⟶ (restrictionLines% actualRRDivisorSheaf) C hregular hdim
      (finitePrime Prime (InfinitePlace K) q) :=
  ((restrictionCancel% actualRRPositiveCancellation) C hregular hdim q
      One (ArithCoh.Faltings.Calculus.originalUnit_locallyRankOne C.X)).inv ≫
    (insertionSequence ((restrictionLines% actualRRPrimeImmersion) C q)
      (sheafTensor Pq[q] One)).f ≫
    (sheafTensorRightUnitIso (sheafTensor Pq[q] One)).inv ≫
    (actualRRPrimeSingletonWordIso C hregular hdim q).inv


#check @actualRRPrimeSingletonWordIso
#print axioms actualRRPrimeSingletonWordIso
#check @actualRRPrimeSingletonCanonicalSection
#print axioms actualRRPrimeSingletonCanonicalSection

end ArithCoh.Faltings.RiemannRochConstruction
