import FaltingsRRVerticalFiniteIndex
import FaltingsRRActualH0TorsionDirect
import RequestProject.Faltings.OriginalPointNormHaarDiscrete
import Mathlib.LinearAlgebra.Quotient.Basic
import Lean.Util.CollectAxioms

/-! Source-only actual mixed-coordinate specialization of the checked
vertical embedded index identity. No chosen lattice embedding is a premise.
The H1 map is explicitly descended through the original torsion quotient;
this is not the archimedean determinant/norm comparison. -/
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh ArithCoh.Faltings.Calculus
local macro "verticalIndex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `FaltingsRRVerticalFiniteIndex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalCoordinates%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalPointNormHaarCoordinates
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
local macro "verticalDiscrete%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore `RequestProject.Faltings.OriginalPointNormHaarDiscrete
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId.eraseMacroScopes))
namespace ArithCoh.Faltings.RiemannRochConstruction
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) [IsIntegral C.X]
  (hregular : ∀ y : C.X,
    ((IsLocalRing.maximalIdeal (C.X.presheaf.stalk y)).spanFinrank : WithBot ℕ∞) =
      ringKrullDim (C.X.presheaf.stalk y))
  (hdim : ∀ y : C.X, ringKrullDim (C.X.presheaf.stalk y) ≤ 2)
  (x : {x : C.X // ringKrullDim (C.X.presheaf.stalk x) = 1})
  (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
  (hx : C.f x.1 = originalFiniteBasePrime v)
  (N : C.X.Modules) (hN : LocallyRankOne N)


private abbrev verticalUpper :=
  originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN
private theorem verticalUpper_line : LocallyRankOne (verticalUpper C hregular hdim x v hx N hN) :=
  originalRegularModel_verticalPositiveTwist_locallyRankOne C hregular hdim x v hx N hN
local notation "M" => verticalUpper C hregular hdim x v hx N hN
local notation "hM" => verticalUpper_line C hregular hdim x v hx N hN
local notation "B" q:arg => (verticalIndex% verticalB) C hregular hdim x v hx N hN q
local notation "Q" q:arg => (verticalIndex% verticalQ) C hregular hdim x v hx N hN q
local notation "TA" => (verticalIndex% verticalTorA) C hregular hdim x v hx N hN
local notation "TB" => (verticalIndex% verticalTorB) C hregular hdim x v hx N hN
local notation "f0" => (verticalIndex% verticalF) C hregular hdim x v hx N hN 0
local notation "ff" => (verticalIndex% verticalFreeMap) C hregular hdim x v hx N hN

private def verticalActualMixed0 : B 0 →ₗ[ℤ] originalHRMixedSpace C M 0 :=
  (verticalCoordinates% originalHRMixedMap) C M hM 0

private theorem verticalActualMixed0_injective :
    Function.Injective (verticalActualMixed0 C hregular hdim x v hx N hN) := by
  rw [← LinearMap.ker_eq_bot]
  change LinearMap.ker ((verticalCoordinates% originalHRMixedMap) C M hM 0) = ⊥
  rw [(verticalDiscrete% originalHRMixedMap_ker) C M hM 0]
  have hT := Submodule.isTorsionFree_iff_torsion_eq_bot.mp
    (originalArithmeticH0_isTorsionFree_direct C M hM)
  rw [hT]
  rfl

private def verticalActualMixedFree1 : (B 1 ⧸ TB) →ₗ[ℤ] originalHRMixedSpace C M 1 :=
  let j := (verticalCoordinates% originalHRMixedMap) C M hM 1
  let T := Submodule.torsion (𝓞 K) (HR (baseHom C.f) M 1)
  let h : T.restrictScalars ℤ ≤ LinearMap.ker j :=
    ((verticalDiscrete% originalHRMixedMap_ker) C M hM 1).symm.le
  ((T.restrictScalars ℤ).liftQ j h).comp
    (Submodule.Quotient.restrictScalarsEquiv ℤ T).symm.toLinearMap

private theorem verticalActualMixedFree1_injective :
    Function.Injective (verticalActualMixedFree1 C hregular hdim x v hx N hN) := by
  let j := (verticalCoordinates% originalHRMixedMap) C M hM 1
  let T := Submodule.torsion (𝓞 K) (HR (baseHom C.f) M 1)
  let h : T.restrictScalars ℤ ≤ LinearMap.ker j :=
    ((verticalDiscrete% originalHRMixedMap_ker) C M hM 1).symm.le
  have hker : LinearMap.ker j ≤ T.restrictScalars ℤ :=
    ((verticalDiscrete% originalHRMixedMap_ker) C M hM 1).le
  exact (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ j h hker)).comp
    (Submodule.Quotient.restrictScalarsEquiv ℤ T).symm.injective

/-- The checked index identity is now evaluated on the original upper
mixed realizations and their literal compositions with the original row maps.
Q1 and both original H1 torsion orders are unchanged. -/
theorem verticalActualMixedFiniteIndexIdentity :
    (LinearMap.range ((verticalActualMixed0 C hregular hdim x v hx N hN).comp
      ((f0).restrictScalars ℤ))).toAddSubgroup.relIndex
        (LinearMap.range (verticalActualMixed0 C hregular hdim x v hx N hN)).toAddSubgroup *
          Nat.card TA * Nat.card (Q 1) =
    (LinearMap.range ((verticalActualMixedFree1 C hregular hdim x v hx N hN).comp
      ((ff).restrictScalars ℤ))).toAddSubgroup.relIndex
        (LinearMap.range (verticalActualMixedFree1 C hregular hdim x v hx N hN)).toAddSubgroup *
          Nat.card TB * Nat.card (Q 0) :=
  (verticalIndex% vertical_embedded_finite_index_identity) C hregular hdim x v hx N hN
    (verticalActualMixed0 C hregular hdim x v hx N hN)
    (verticalActualMixed0_injective C hregular hdim x v hx N hN)
    (verticalActualMixedFree1 C hregular hdim x v hx N hN)
    (verticalActualMixedFree1_injective C hregular hdim x v hx N hN)

end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalActualMixedFiniteIndexIdentity
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
