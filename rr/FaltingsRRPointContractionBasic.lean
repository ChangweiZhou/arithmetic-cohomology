import FaltingsRRPointEquationCofactors
import RequestProject.SerreLambda.ExtEquationChangeAdapter
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Lean.Util.CollectAxioms

/-! SOURCE ONLY. Finite contraction calculation for the actual point
cochain. This uses the original Clifford left contraction and the existing
equation adapter, not a new resolution or a duality assumption. -/
set_option stderrAsMessages false
noncomputable section
open scoped BigOperators
open ArithCoh.SerreLambda ArithCoh.SerreLambda.ExtEquationChange
namespace ArithCoh.Faltings.RRPointLaurent
variable {R : Type} [CommRing R] {N : ℕ}

/-- The actual left contraction on an ordered point-coordinate wedge. -/
theorem pointContract_multivector (d : Module.Dual R (Fin N → R)) :
    ∀ j (v : Fin (j+1) → (Fin N → R)),
      exteriorContract d (ExteriorAlgebra.ιMulti R (j+1) v) =
        ∑ i : Fin (j+1), (-1 : R)^i.val •
          (d (v i) • ExteriorAlgebra.ιMulti R j (i.removeNth v)) := by
  intro j
  induction j with
  | zero =>
    intro v
    change exteriorContract d (ExteriorAlgebra.ιMulti R 1 v) =
      ∑ i : Fin 1, (-1 : R)^i.val •
        (d (v i) • ExteriorAlgebra.ιMulti R 0 (i.removeNth v))
    rw [Fin.sum_univ_one]
    simp only [ExteriorAlgebra.ιMulti_succ_apply,
      ExteriorAlgebra.ιMulti_zero_apply, mul_one,
      CliffordAlgebra.contractLeft_ι, Fin.val_zero, pow_zero, one_smul,
      Algebra.smul_def]
    simp only [map_one, one_mul]
  | succ j ih =>
    intro v
    have hremove (i : Fin (j+1)) :
        i.succ.removeNth v = Fin.cons (v 0) (i.removeNth (Fin.tail v)) := by
      funext r
      refine Fin.cases ?_ (fun r => ?_) r
      · simp [Fin.removeNth_apply]
      · simp [Fin.removeNth_apply, Fin.tail]
    conv_rhs => rw [Fin.sum_univ_succ]
    rw [ExteriorAlgebra.ιMulti_succ_apply, CliffordAlgebra.contractLeft_ι_mul, ih]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.removeNth_zero]
    rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hremove, ExteriorAlgebra.ιMulti_succ_apply]
    simp only [Fin.cons_zero, Fin.tail_cons, Fin.val_succ, pow_succ,
      mul_neg_one, neg_smul, mul_smul_comm]
    rfl

/-- The finite determinant expansion with the original pairing convention:
functionals index columns, vectors index rows. -/
theorem pointPairing_laplace (j : ℕ)
    (d : Module.Dual R (Fin N → R))
    (m : Fin j → Module.Dual R (Fin N → R))
    (v : Fin (j+1) → (Fin N → R)) :
    exteriorPower.pairingDual R (Fin N → R) j (exteriorPower.ιMulti R j m)
      (∑ i : Fin (j+1), (-1 : R)^i.val •
        (d (v i) • exteriorPower.ιMulti R j (i.removeNth v))) =
      exteriorPower.pairingDual R (Fin N → R) (j+1)
        (exteriorPower.ιMulti R (j+1) (Fin.cons d m))
        (exteriorPower.ιMulti R (j+1) v) := by
  simp only [map_sum, map_smul, exteriorPower.pairingDual_ιMulti_ιMulti,
    smul_eq_mul]
  rw [Matrix.det_succ_column_zero]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Matrix.of_apply, Fin.cons_zero, Matrix.submatrix_apply,
    Fin.cons_succ, Fin.removeNth_apply, mul_assoc]
  apply congrArg (fun z : R => (-1 : R)^i.val * (d (v i) * z))
  apply congrArg Matrix.det
  ext r k
  rfl

end ArithCoh.Faltings.RRPointLaurent

open Lean Elab Command
run_cmd do
  for name in [``ArithCoh.Faltings.RRPointLaurent.pointContract_multivector,
      ``ArithCoh.Faltings.RRPointLaurent.pointPairing_laplace] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
