module
public import RequestProject.Parshin.K4Pencil.Height
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
open Matrix
namespace ArithCoh.Parshin.ModuliChart
open ArithCoh.Parshin.Ramification

def periodBlock (R : Matrix (Fin 6) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j => ![R 3 j,R 4 j,R 5 j] i

theorem conserved_period_factor (R : Matrix (Fin 6) (Fin 3) ℂ)
    (h : (incidenceMatrix : Matrix (Fin 4) (Fin 6) ℂ)*R = 0) :
    R = cycleMatrix*periodBlock R := by
  have h1 (j : Fin 3) := congrFun (congrFun h 1) j
  have h2 (j : Fin 3) := congrFun (congrFun h 2) j
  have h3 (j : Fin 3) := congrFun (congrFun h 3) j
  simp [incidenceMatrix,Matrix.mul_apply,Fin.sum_univ_succ] at h1 h2 h3
  ext i j
  fin_cases i <;> simp [cycleMatrix,periodBlock,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.cons_val_two]
  · linear_combination -h1 j
  · linear_combination -h2 j
  · linear_combination -h3 j

theorem central_period_block : periodBlock (cycleMatrix : Matrix (Fin 6) (Fin 3) ℂ) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [periodBlock,cycleMatrix,Matrix.one_apply,Matrix.cons_val_two]
end ArithCoh.Parshin.ModuliChart
