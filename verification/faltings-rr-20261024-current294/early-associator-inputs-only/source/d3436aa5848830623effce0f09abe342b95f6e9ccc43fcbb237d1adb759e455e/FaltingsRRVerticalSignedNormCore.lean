import FaltingsRRVerticalHeadCoherence
import RequestProject.Archimedean.ComplexPointInsertion.ComplexPointCohomologyInsertion
import RequestProject.Archimedean.ComplexPointInsertion.ActualSwapCohomology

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

#eval (do
  let err ← IO.getStderr
  err.putStrLn "BEGIN FaltingsRRVerticalSignedStep.actualRRVerticalSignedStepNorm"
  err.flush : IO Unit)


/-- This function is the pullback of the given suffix packet along the
specific original signed-factor map; it is not an extra metric parameter. -/
def actualRRVerticalSignedStepNorm (positive : Bool) (w : InfinitePlace K) :
    pointLambda C w.embedding (complexLine C w.embedding
      (sheafTensor (if positive then Pₚ else Iₚ) N)) → ℝ :=
  fun x =>
    let d := determinantEquiv (baseHom (complexFibreMap C w.embedding))
      (actualRRVerticalSignedFactorTailIso C hregular hdim p hp w.embedding N hN positive)
    ν w (d.toFun x)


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

end ArithCoh.Faltings.RiemannRochConstruction

#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalSignedStepNorm

#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalSignedStepNorm_hom

#print axioms ArithCoh.Faltings.RiemannRochConstruction.actualRRVerticalSignedStepNorm_pos
