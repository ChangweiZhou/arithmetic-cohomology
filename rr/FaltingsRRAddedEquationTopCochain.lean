import FaltingsRRAddedEquationProjection
import RequestProject.SerreLambda.RegularSequenceTopExt
import Mathlib.Data.Nat.Choose.Basic
import Lean.Util.CollectAxioms
set_option stderrAsMessages false
noncomputable section
open CategoryTheory CategoryTheory.Abelian
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RRExtraEquation
variable {B : Type*} [CommRing B]
variable {n : ℕ} (F : Fin (n + 1) → B)
/-- The map on the original recursive top vector is not supplied as a premise. -/
theorem signedProjection_top :
    signedProjection (B := B) (n := n) n (equationTopGenerator B (n + 1)) =
      (-1 : B)^n • equationTopGenerator B n := by
  rw [equationTopGenerator_succ, signedProjection_apply]

/-- The exact new top cochain obtained from the old normalized cochain. -/
def appendedTopCochain : EquationHomTerm B (n + 1) (n + 1) :=
  ((equationTopHomEquiv B n).symm 1).comp
    (signedProjection (B := B) (n := n) n)

theorem appendedTopCochain_generator :
    appendedTopCochain (B := B) (n := n) (equationTopGenerator B (n + 1)) =
      (-1 : B)^n := by
  change ((equationTopHomEquiv B n).symm 1)
    (signedProjection (B := B) (n := n) n (equationTopGenerator B (n + 1))) = _
  rw [signedProjection_top (B := B) (n := n), map_smul]
  change (-1 : B)^n *
    equationTopHomEquiv B n ((equationTopHomEquiv B n).symm 1) = _
  rw [LinearEquiv.apply_symm_apply, mul_one]

theorem appendedTopCochain_eq :
    appendedTopCochain (B := B) (n := n) =
      (-1 : B)^n • (equationTopHomEquiv B (n + 1)).symm 1 := by
  apply (equationTopHomEquiv B (n + 1)).injective
  rw [map_smul, LinearEquiv.apply_symm_apply]
  change appendedTopCochain (B := B) (n := n)
    (equationTopGenerator B (n + 1)) = (-1 : B)^n • (1 : B)
  simpa only [smul_eq_mul, mul_one] using
    appendedTopCochain_generator (B := B) (n := n)

/-- This is an equality of the existing categorical Ext classes, not a newly
named quotient or a freely selected finite-duality comparison. -/
theorem appendedTopExt_representative (hF : RegularEquationFamily (n + 1) F) :
    equationTopExtMap F hF (appendedTopCochain (B := B) (n := n)) =
      (-1 : B)^n • equationTopExtGenerator F hF := by
  rw [appendedTopCochain_eq, map_smul]
  rfl

/-- The old ordered geometric orientation turns the actual signed connecting
cochain into the new ordered orientation, with coefficient exactly one. -/
theorem appendedTopExt_ordered (hF : RegularEquationFamily (n + 1) F) :
    (-1 : B)^(n.choose 2) •
      equationTopExtMap F hF (appendedTopCochain (B := B) (n := n)) =
        (-1 : B)^((n + 1).choose 2) • equationTopExtGenerator F hF := by
  rw [appendedTopExt_representative, smul_smul, ← pow_add]
  have hchoose : n.choose 2 + n = (n + 1).choose 2 := by
    have h : (n + 1).choose 2 = n + n.choose 2 := by
      simpa only [Nat.choose_one_right, Nat.reduceAdd] using Nat.choose_succ_succ n 1
    omega
  rw [hchoose]


end ArithCoh.Faltings.RRExtraEquation
open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RRExtraEquation.appendedTopExt_representative,
    ``ArithCoh.Faltings.RRExtraEquation.appendedTopExt_ordered] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
