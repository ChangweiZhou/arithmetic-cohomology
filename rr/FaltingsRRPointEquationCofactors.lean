import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Lean.Util.CollectAxioms

/-! SOURCE ONLY. The finite affine-point matrix belonging to the literal
homogeneous equations X_(r+1)-a_r X_0. This is part of the original point
Čech/Koszul representative calculation, not a trace or duality theorem. -/
set_option stderrAsMessages false
noncomputable section
open scoped BigOperators Classical
namespace ArithCoh.Faltings.RRPointLaurent
variable {R : Type*} [CommRing R] {N : ℕ}

def pointHomogeneousCoordinate (a : Fin N → R) : Fin (N+1) → R :=
  Fin.cases 1 a

def pointEquationMatrix (a : Fin N → R) : Matrix (Fin N) (Fin (N+1)) R :=
  fun r => Fin.cases (-a r) (fun s => if r = s then 1 else 0)

private def pointAugmentedMatrix (a : Fin N → R) : Matrix (Fin (N+1)) (Fin (N+1)) R :=
  Fin.cases (Fin.cases 1 (fun _ => 0)) (pointEquationMatrix a)

private theorem pointAugmentedMatrix_mul_neg (a : Fin N → R) :
    pointAugmentedMatrix a * pointAugmentedMatrix (-a) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [pointAugmentedMatrix, pointEquationMatrix, Matrix.mul_apply,
        Fin.sum_univ_succ, Matrix.one_apply, eq_comm]
  · refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [pointAugmentedMatrix, pointEquationMatrix, Matrix.mul_apply,
        Fin.sum_univ_succ, Matrix.one_apply, eq_comm]

private theorem pointAugmentedMatrix_det (a : Fin N → R) :
    (pointAugmentedMatrix a).det = 1 := by
  have h : (pointAugmentedMatrix a).submatrix Fin.succ Fin.succ = 1 := by
    ext i j
    rfl
  rw [Matrix.det_succ_row_zero]
  simp [pointAugmentedMatrix, Fin.sum_univ_succ, h]

private theorem pointAugmentedMatrix_adjugate (a : Fin N → R) :
    (pointAugmentedMatrix a).adjugate = pointAugmentedMatrix (-a) := by
  calc
    (pointAugmentedMatrix a).adjugate =
        (pointAugmentedMatrix a).adjugate * 1 := (Matrix.mul_one _).symm
    _ = (pointAugmentedMatrix a).adjugate *
        (pointAugmentedMatrix a * pointAugmentedMatrix (-a)) := by
      rw [pointAugmentedMatrix_mul_neg]
    _ = ((pointAugmentedMatrix a).adjugate * pointAugmentedMatrix a) *
        pointAugmentedMatrix (-a) := (Matrix.mul_assoc _ _ _).symm
    _ = pointAugmentedMatrix (-a) := by
      rw [Matrix.adjugate_mul, pointAugmentedMatrix_det, one_smul, Matrix.one_mul]

/-- The actual cofactor, including its original column-deletion sign. -/
theorem pointEquationMatrix_cofactor (a : Fin N → R) (i : Fin (N+1)) :
    (-1 : R)^i.val * ((pointEquationMatrix a).submatrix id i.succAbove).det =
      pointHomogeneousCoordinate a i := by
  have h := congrArg (fun M : Matrix (Fin (N+1)) (Fin (N+1)) R => M i 0)
    (pointAugmentedMatrix_adjugate a)
  dsimp only at h
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix] at h
  have hm : (pointAugmentedMatrix a).submatrix (0 : Fin (N+1)).succAbove i.succAbove =
      (pointEquationMatrix a).submatrix id i.succAbove := by
    ext r s
    simp only [Matrix.submatrix_apply, Fin.zero_succAbove,
      pointAugmentedMatrix, Fin.cases_succ, id_eq]
  have hi : pointAugmentedMatrix (-a) i 0 = pointHomogeneousCoordinate a i := by
    refine Fin.cases ?_ (fun r => ?_) i <;>
      simp [pointAugmentedMatrix, pointEquationMatrix, pointHomogeneousCoordinate]
  simpa only [Fin.val_zero, zero_add, hm, hi] using h

private theorem fin_val_sum_choose : ∀ n : ℕ,
    (∑ i : Fin n, i.val) = n.choose 2 := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, Nat.choose_succ_succ, Nat.choose_one_right]
      change n.choose 2 + n = n + n.choose 2
      exact Nat.add_comm _ _

private theorem pointTop_sign (i : Fin (N+1)) :
    (-1 : R)^((∑ k ∈ Finset.univ.erase i, k.val) + N + N.choose 2) =
      (-1 : R)^i.val := by
  let e := (∑ k ∈ Finset.univ.erase i, k.val) + N + N.choose 2
  have hs : (∑ k ∈ Finset.univ.erase i, k.val) + i.val =
      (N+1).choose 2 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ i), fin_val_sum_choose]
  have hc : (N+1).choose 2 = N + N.choose 2 := by
    simpa only [Nat.choose_one_right] using Nat.choose_succ_succ N 1
  have he : Even (e + i.val) := by
    refine ⟨N + N.choose 2, ?_⟩
    dsimp only [e]
    omega
  change (-1 : R)^e = (-1 : R)^i.val
  calc
    (-1 : R)^e = (-1 : R)^e * ((-1 : R)^i.val * (-1 : R)^i.val) := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    _ = ((-1 : R)^e * (-1 : R)^i.val) * (-1 : R)^i.val :=
      (mul_assoc _ _ _).symm
    _ = (-1 : R)^i.val := by rw [← pow_add, he.neg_one_pow, one_mul]

/-- The coefficient of the ORIGINAL recursive top equation generator is
exactly a_i, not a scalar chosen by imposing trace one. Dividing by X_i gives
the local supported-point lift a_i/X_i. -/
theorem pointEquationMatrix_topCoefficient (a : Fin N → R) (i : Fin (N+1)) :
    (-1 : R)^((∑ k ∈ Finset.univ.erase i, k.val) + N + N.choose 2) *
        ((pointEquationMatrix a).submatrix id i.succAbove).det =
      pointHomogeneousCoordinate a i := by
  rw [pointTop_sign]
  exact pointEquationMatrix_cofactor a i

end ArithCoh.Faltings.RRPointLaurent
open Lean Elab Command
run_cmd do
  for name in [
    ``ArithCoh.Faltings.RRPointLaurent.pointEquationMatrix_cofactor,
    ``ArithCoh.Faltings.RRPointLaurent.pointEquationMatrix_topCoefficient] do
    let axioms ← Lean.collectAxioms name
    logInfo m!"{name}: {axioms}"
    unless axioms.all (fun n => n == ``propext || n == ``Classical.choice || n == ``Quot.sound) do
      throwError "Unexpected axiom in {name}: {axioms}"
