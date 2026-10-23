import FaltingsRRVerticalPowerTailNormCore
import FaltingsRRVerticalPowerSuccessorEvaluation

/-! Telescoping is along the literal signed power
and literal suffix used by finite06. No support ordering/descent theorem and
no universal divisor recurrence is imposed. -/
noncomputable section
set_option autoImplicit false
set_option stderrAsMessages false
set_option Elab.async false
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
open ArithCoh.Archimedean ArithCoh.SerreLambda ArithCoh.DRR.Divisor
open ArithCoh.DRR.HorizontalIteration
open ArithCoh.Archimedean.ComplexPointInsertion
open ArithCoh.Archimedean.ComplexPointInsertion.ActualSwapCohomology
open scoped Classical TensorProduct
local macro "powerChiLines%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualSignedDivisorLines
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "powerChiNorm%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualFiniteSignedNorm
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "powerChiFactors%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualVerticalSignedFactors
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "powerChiNativeDivisor%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRActualNativeDivisorDegree
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "powerChiDensity%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `RequestProject.Faltings.OriginalPointNormHaarDensityContinuation
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
section Power
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (p : (powerChiLines% actualRRPrime) C) (hp : (C.f p.1).asIdeal ≠ ⊥)
  (N : C.X.Modules) (hN : LocallyRankOne N)
  (ν : ∀ w : InfinitePlace K, pointLambda C w.embedding (complexLine C w.embedding N) → ℝ)
  (hν : ∀ w (c : ℂ) x, ν w (c • x) = ‖c‖ * ν w x)
  (hνpos : ∀ w x, x ≠ 0 → 0 < ν w x)
local notation "Power" b:arg n:arg => (powerChiLines% actualRRPrimePower) C hregular hdim p b n
local notation "hPower" b:arg n:arg => (powerChiLines% actualRRPrimePower_locallyRankOne) C hregular hdim p b n
local notation "M" b:arg n:arg => sheafTensor (Power b n) N
local notation "hM" b:arg n:arg => sheafTensor_locallyRankOne (Power b n) N (hPower b n) hN
local notation "v" => (powerChiLines% actualRRVerticalPlace) C p hp
local notation "hx" => (powerChiLines% actualRRVerticalPlace_image) C p hp
local notation "χO" => originalVerticalComponent_anyLine_eulerDimension C p v hx
  (SheafOfModules.unit (Scheme.ringCatSheaf (originalVerticalComponentScheme C p v hx)))
  (originalUnit_locallyRankOne _)
local notation "logNv" => Real.log (Ideal.absNorm (IsDedekindDomain.HeightOneSpectrum.asIdeal (v)) : ℝ)
local notation "α" => actualRRNativePrimeRestrictionDegree C p hp hregular hdim p
local notation "dN" => actualRRNativeRestrictionDegree C p hp N hN
local notation "μ" b:arg n:arg => actualRRVerticalPowerTailNorm C hregular hdim p hp N hN ν b n
local notation "χN" => (powerChiDensity% originalPointNormHaarChi) C N hN ν
local notation "χM" b:arg n:arg => (powerChiDensity% originalPointNormHaarChi) C
  (M b n) (hM b n) (μ b n)


/- Elaborate the exact closed let expression without propagating the declaration's
higher-order result metavariable through its local line/instance binders. -/
local elab "inferredPowerSuccessor%" termSyntax:term : term =>
  Lean.Elab.Term.withoutErrToSorry do
    let value ← Lean.Elab.Term.elabTerm termSyntax none
    Lean.Elab.Term.synthesizeSyntheticMVarsNoPostponing
    Lean.instantiateMVars value

#eval IO.eprintln "BEGIN ORIGINAL SUCCESSOR THREE-FACTOR APPLICATION"

private def verticalPowerSuccessor_norm_pointwise (positive : Bool) (n : ℕ)
    (w : InfinitePlace K)
    (x : pointLambda C w.embedding (complexLine C w.embedding (M positive (n+1)))) :=
  inferredPowerSuccessor% (
    let F := if positive then (powerChiLines% actualRRPrimePositive) C hregular hdim p
      else (powerChiLines% actualRRPrimeNegative) C p
    let hF : LocallyRankOne F := by
      cases positive
      · exact (powerChiLines% actualRRPrimeNegative_locallyRankOne) C hregular hdim p
      · exact (powerChiLines% actualRRPrimePositive_locallyRankOne) C hregular hdim p
    let Q := sheafTensor F (M positive n)
    let hQ := sheafTensor_locallyRankOne F (M positive n) hF (hM positive n)
    let E := tensorAssocLineIso F (Power positive n) N hF (hPower positive n) hN
    letI : FiniteDimensional ℂ (HR (baseHom (complexFibreMap C w.embedding))
        ((Scheme.Modules.pullback (complexFibreι C w.embedding)).obj (M positive (n+1))) 0) :=
      complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding (M positive (n+1)))
        (pullback_locallyRankOne (complexFibreι C w.embedding) (M positive (n+1)) (hM positive (n+1))) 0
    letI : FiniteDimensional ℂ (HR (baseHom (complexFibreMap C w.embedding))
        ((Scheme.Modules.pullback (complexFibreι C w.embedding)).obj (M positive (n+1))) 1) :=
      complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding (M positive (n+1)))
        (pullback_locallyRankOne (complexFibreι C w.embedding) (M positive (n+1)) (hM positive (n+1))) 1
    letI : FiniteDimensional ℂ (HR (baseHom (complexFibreMap C w.embedding))
        ((Scheme.Modules.pullback (complexFibreι C w.embedding)).obj Q) 0) :=
      complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding Q)
        (pullback_locallyRankOne (complexFibreι C w.embedding) Q hQ) 0
    letI : FiniteDimensional ℂ (HR (baseHom (complexFibreMap C w.embedding))
        ((Scheme.Modules.pullback (complexFibreι C w.embedding)).obj Q) 1) :=
      complexFibre_line_cohomology_finite C w.embedding (complexLine C w.embedding Q)
        (pullback_locallyRankOne (complexFibreι C w.embedding) Q hQ) 1
    verticalPowerNormEvaluation_threeFactors
      (X := complexFibre C w.embedding)
      (L := (Scheme.Modules.pullback (complexFibreι C w.embedding)).obj (M positive (n+1)))
      («M» := (Scheme.Modules.pullback (complexFibreι C w.embedding)).obj Q)
      (N := (Scheme.Modules.pullback (complexFibreι C w.embedding)).obj (M positive n))
      (Q := (Scheme.Modules.pullback (complexFibreι C w.embedding)).obj N)
      (baseHom (complexFibreMap C w.embedding))
      (actualRRVerticalPowerTailComplexIso C hregular hdim p hp w.embedding N hN positive (n+1))
      ((Scheme.Modules.pullback (complexFibreι C w.embedding)).mapIso E)
      (actualRRVerticalSignedFactorTailIso C hregular hdim p hp w.embedding
        (M positive n) (hM positive n) positive)
      (actualRRVerticalPowerTailComplexIso C hregular hdim p hp w.embedding N hN positive n)
      (actualRRVerticalPowerTailComplexIso_succ C hregular hdim p hp w.embedding N hN positive n)
      (ν w) x
  )

#eval IO.eprintln "ORIGINAL SUCCESSOR THREE-FACTOR DECLARATION RETURNED"
end «Power»
end ArithCoh.Faltings.RiemannRochConstruction

open Lean Elab Command
run_cmd do
  let name := Lean.mkPrivateNameCore `FaltingsRRVerticalPowerSuccessorPointwise
    `ArithCoh.Faltings.RiemannRochConstruction.verticalPowerSuccessor_norm_pointwise
  let id := Lean.mkIdent name
  Lean.Elab.Command.elabCommand (← `(#check @$id:ident))
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
