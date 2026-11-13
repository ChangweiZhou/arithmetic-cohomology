import FaltingsRRVerticalFiniteIndex
import FaltingsOriginalArithmeticTorsionFinite
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Lean.Util.CollectAxioms

/-! Literal logarithmic consumer of the checked original vertical six-term
index identity. No Haar comparison, complex isometry, or chi increment is
assumed. Both H1 torsion terms and supported Q1 remain. -/
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.SheafCoh
open ArithCoh.Faltings.Calculus ArithCoh.DRR ArithCoh.TwistGeneration
local macro "verticalIndex%" n:ident : term =>
  return Lean.mkIdent (Lean.mkPrivateNameCore
    `FaltingsRRVerticalFiniteIndex
    (`ArithCoh.Faltings.RiemannRochConstruction ++ n.getId))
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

private abbrev verticalLogQ := (verticalIndex% verticalQ) C hregular hdim x v hx N hN
private abbrev verticalLogTA := (verticalIndex% verticalTorA) C hregular hdim x v hx N hN
private abbrev verticalLogTB := (verticalIndex% verticalTorB) C hregular hdim x v hx N hN
private abbrev verticalLogI0 := (verticalIndex% verticalIndex0) C hregular hdim x v hx N hN
private abbrev verticalLogI1 := (verticalIndex% verticalIndex1) C hregular hdim x v hx N hN
local notation "Q" q:arg => verticalLogQ C hregular hdim x v hx N hN q
local notation "TA" => verticalLogTA C hregular hdim x v hx N hN
local notation "TB" => verticalLogTB C hregular hdim x v hx N hN
local notation "I0" => verticalLogI0 C hregular hdim x v hx N hN
local notation "I1" => verticalLogI1 C hregular hdim x v hx N hN

private theorem vertical_TorA_finite : Finite TA := by
  change Finite (Submodule.torsion (𝓞 K) (HR (baseHom C.f) N 1))
  exact originalArithmeticHqTorsion_finite C N hN 1

private theorem vertical_TorB_finite : Finite TB := by
  change Finite (Submodule.torsion (𝓞 K)
    (HR (baseHom C.f)
      (originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN) 1))
  exact originalArithmeticHqTorsion_finite C
    (originalRegularModel_verticalPositiveTwist C hregular hdim x v hx N hN)
    (originalRegularModel_verticalPositiveTwist_locallyRankOne
      C hregular hdim x v hx N hN) 1

private theorem vertical_index0_ne_zero : I0 ≠ 0 := by
  letI := (verticalIndex% vertical_Q_finite) C hregular hdim x v hx N hN 0
  intro hz
  have h := (verticalIndex% vertical_Q0_order) C hregular hdim x v hx N hN
  change Nat.card (Q 0) = I0 * Nat.card (LinearMap.ker
    ((verticalIndex% verticalF) C hregular hdim x v hx N hN 1)) at h
  rw [hz, zero_mul] at h
  exact (Nat.card_pos.ne' : Nat.card (Q 0) ≠ 0) h

private theorem vertical_index1_ne_zero : I1 ≠ 0 := by
  letI := vertical_TorA_finite C hregular hdim x v hx N hN
  letI := (verticalIndex% vertical_Q_finite) C hregular hdim x v hx N hN 1
  intro hz
  have h := (verticalIndex% vertical_finite_index_identity) C hregular hdim x v hx N hN
  change I0 * Nat.card TA * Nat.card (Q 1) =
    I1 * Nat.card TB * Nat.card (Q 0) at h
  rw [hz, zero_mul, zero_mul] at h
  exact mul_ne_zero
    (mul_ne_zero (vertical_index0_ne_zero C hregular hdim x v hx N hN)
      (Nat.card_pos.ne' : Nat.card TA ≠ 0))
    (Nat.card_pos.ne' : Nat.card (Q 1) ≠ 0) h

/-- The literal finite-index expression equals supported log Euler, with Q1
retained. This supplies the arithmetic input once the Haar row ratio is attached. -/
theorem verticalFiniteIndexLogIdentity :
    Real.log (I0 : ℝ) - Real.log (I1 : ℝ) +
        Real.log (Nat.card TA : ℝ) - Real.log (Nat.card TB : ℝ) =
      Real.log (Nat.card (Q 0) : ℝ) - Real.log (Nat.card (Q 1) : ℝ) := by
  letI := vertical_TorA_finite C hregular hdim x v hx N hN
  letI := vertical_TorB_finite C hregular hdim x v hx N hN
  letI := (verticalIndex% vertical_Q_finite) C hregular hdim x v hx N hN 0
  letI := (verticalIndex% vertical_Q_finite) C hregular hdim x v hx N hN 1
  have hi0 : (I0 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (vertical_index0_ne_zero C hregular hdim x v hx N hN)
  have hi1 : (I1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (vertical_index1_ne_zero C hregular hdim x v hx N hN)
  have hta : (Nat.card TA : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have htb : (Nat.card TB : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq0 : (Nat.card (Q 0) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hq1 : (Nat.card (Q 1) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have h := congrArg (fun n : ℕ => Real.log (n : ℝ))
    ((verticalIndex% vertical_finite_index_identity) C hregular hdim x v hx N hN)
  change Real.log ((I0 * Nat.card TA * Nat.card (Q 1) : ℕ) : ℝ) =
    Real.log ((I1 * Nat.card TB * Nat.card (Q 0) : ℕ) : ℝ) at h
  simp only [Nat.cast_mul, Real.log_mul (mul_ne_zero hi0 hta) hq1,
    Real.log_mul hi0 hta, Real.log_mul (mul_ne_zero hi1 htb) hq0,
    Real.log_mul hi1 htb] at h
  linarith

end ArithCoh.Faltings.RiemannRochConstruction
open Lean Elab Command
run_cmd do
  let name := ``ArithCoh.Faltings.RiemannRochConstruction.verticalFiniteIndexLogIdentity
  let axioms ← Lean.collectAxioms name
  logInfo m!"{name}: {axioms}"
  unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
    throwError "Unexpected axiom in {name}: {axioms}"
