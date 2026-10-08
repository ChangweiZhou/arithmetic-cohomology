module
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 2000000
@[expose] public section
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymCoverDiagnostics

/-! Solved conductance blocks of a star with a nonzero Dirichlet conductance.
For a tripod character supported on a nonempty set S, k is the sum of the
conductances of S; the remaining tails have lengths x,y. These inverse and
Poisson certificates are independently meaningful. Assembly into the entire
112-vertex character Green kernel is a separate theorem, not assumed here. -/

section General
variable {I : Type*} [Fintype I]

def starBlockAction (ell : I → ℝ) (k : ℝ) (u : Option I → ℝ) : Option I → ℝ
  | none => k*u none + ∑ i,(u none-u (some i))/ell i
  | some i => (u (some i)-u none)/ell i

def starBlockResponse (ell : I → ℝ) (k : ℝ) (b : Option I → ℝ) : Option I → ℝ
  | none => (b none + ∑ i,b (some i))/k
  | some i => (b none + ∑ j,b (some j))/k + ell i*b (some i)

/-- The Poisson response is constructed; a solved equation is not an input. -/
theorem starBlockAction_response (ell : I → ℝ) (k : ℝ)
    (hell : ∀ i,ell i ≠ 0) (hk : k ≠ 0) (b : Option I → ℝ) :
    starBlockAction ell k (starBlockResponse ell k b) = b := by
  funext v
  cases v with
  | none =>
      have hterm (i : I) :
          ((b none + ∑ j,b (some j))/k -
            ((b none + ∑ j,b (some j))/k + ell i*b (some i)))/ell i = -b (some i) := by
        field_simp [hell i]
        ring
      simp only [starBlockAction,starBlockResponse,hterm,Finset.sum_neg_distrib]
      field_simp [hk]
      ring
  | some i =>
      simp only [starBlockAction,starBlockResponse]
      field_simp [hell i]
      ring

end General

def starConductanceTwo (k x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![k+1/x,-1/x; -1/x,1/x]

def starInverseTwo (k x : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1/k,1/k; 1/k,x+1/k]

def starConductanceThree (k x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![k+1/x+1/y,-1/x,-1/y; -1/x,1/x,0; -1/y,0,1/y]

def starInverseThree (k x y : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1/k,1/k,1/k; 1/k,x+1/k,1/k; 1/k,1/k,y+1/k]

theorem star_matrix_two_inverse {k x : ℝ} (hk : k ≠ 0) (hx : x ≠ 0) :
    starConductanceTwo k x * starInverseTwo k x = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [starConductanceTwo,starInverseTwo,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    field_simp [hk,hx] <;> ring

theorem star_matrix_three_inverse {k x y : ℝ}
    (hk : k ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    starConductanceThree k x y * starInverseThree k x y = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [starConductanceThree,starInverseThree,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    field_simp [hk,hx,hy] <;> ring

/-- The two-edge elliptic-chain character block with one excluded endpoint. -/
def chainConductance (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1/a+1/b,-1/b; -1/b,1/b]

def chainInverse (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![a,a; a,a+b]

theorem chain_matrix_inverse {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    chainConductance a b * chainInverse a b = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chainConductance,chainInverse,Matrix.mul_apply,Fin.sum_univ_succ] <;>
    field_simp [ha,hb] <;> ring

end ArithCoh.Parshin.PrymCoverDiagnostics
