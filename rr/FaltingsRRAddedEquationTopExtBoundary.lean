import FaltingsRRAddedEquationTopSyzygy
import FaltingsRRAddedEquationNaturality
import Lean.Util.CollectAxioms
set_option stderrAsMessages false
noncomputable section
open CategoryTheory CategoryTheory.Abelian
open ArithCoh.RelativeCanonical ArithCoh.SerreLambda
namespace ArithCoh.Faltings.RRExtraEquation
variable {B : Type*} [CommRing B]
variable {k : ℕ} (F : Fin (k + 2) → B) (hF : RegularEquationFamily (k + 2) F)

run_cmd do
  let h ← IO.getStderr
  h.putStrLn "ADDED: top Ext boundary imports complete"
  h.flush
/-- The Yoneda connecting class really induces the computed signed top
cochain. This connects the actual row induction to the actual Ext coordinate. -/
theorem topExt_boundary
    (φ : EquationHomTerm B (k + 1) (k + 1)) :
    (appendedBoundaryClass F hF).comp
        (equationTopExtMap (oldEquations F) hF.1 φ) (by omega) =
      equationTopExtMap F hF
        (φ.comp (signedProjection (B := B) (n := k + 1) (k + 1))) := by
  change (appendedBoundaryClass F hF).comp
    (equationExtensionMap (oldEquations F) hF.1 (k + 1) (ModuleCat.of B B)
      (equationTopSyzygyHomEquiv (oldEquations F) hF.1 φ)) _ = _
  rw [equationExtensionMap_apply, ← Ext.comp_assoc_of_third_deg_zero,
    ← appendedExtension_naturality F hF (k + 1),
    Ext.comp_assoc_of_second_deg_zero, Ext.mk₀_comp_mk₀,
    topSyzygyHom_projection]
  rfl

/-- On the existing recursive generators, the actual Yoneda boundary is
precisely the sign forced by the appended resolution. -/
theorem topExtGenerator_boundary :
    (appendedBoundaryClass F hF).comp
        (equationTopExtGenerator (oldEquations F) hF.1) (by omega) =
      (-1 : B)^(k + 1) • equationTopExtGenerator F hF := by
  exact (topExt_boundary F hF ((equationTopHomEquiv B (k + 1)).symm 1)).trans
    (appendedTopExt_representative F hF)

/-- The actual connecting class sends the existing ordered geometric
fundamental class to the new ordered class with coefficient exactly +1. -/
theorem orderedTopExtGenerator_boundary :
    (appendedBoundaryClass F hF).comp
        ((-1 : B)^((k + 1).choose 2) •
          equationTopExtGenerator (oldEquations F) hF.1) (by omega) =
      (-1 : B)^((k + 2).choose 2) • equationTopExtGenerator F hF := by
  rw [Ext.comp_smul, topExtGenerator_boundary, smul_smul, ← pow_add]
  have hchoose : (k + 1).choose 2 + (k + 1) = (k + 2).choose 2 := by
    have h : (k + 2).choose 2 = (k + 1) + (k + 1).choose 2 := by
      simpa only [Nat.choose_one_right, Nat.reduceAdd] using Nat.choose_succ_succ (k + 1) 1
    omega
  rw [hchoose]

/-- The exact actual Cartier-row representative identity needed by the
horizontal RR residue pairing. No connecting map or scalar is a premise. -/
theorem cartierOrderedTopExtGenerator_boundary :
    (cartierRow_shortExact F hF).extClass.comp
        ((-1 : B)^((k + 1).choose 2) •
          equationTopExtGenerator (oldEquations F) hF.1) (by omega) =
      (-1 : B)^((k + 2).choose 2) • equationTopExtGenerator F hF := by
  rw [← appendedBoundaryClass_eq_cartier F hF]
  exact orderedTopExtGenerator_boundary F hF


end ArithCoh.Faltings.RRExtraEquation
open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RRExtraEquation.cartierOrderedTopExtGenerator_boundary] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
