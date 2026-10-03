module

public import RequestProject.RelativeCanonical.RegularSequenceBridge
public import Mathlib.Algebra.Module.PUnit
public import Mathlib.LinearAlgebra.Basis.Prod
public import Mathlib.RingTheory.Finiteness.Prod

/-!
# The finite signed complex of an ordered equation family

The terms are constructed recursively, adjoining the final equation each time.
They are actual finite free modules, and are zero above the number of equations.
The differential on an adjoined summand is `(x,y) ↦ (d x + f • y, -d y)`.
No exactness or duality is included in this construction as an assumption.
-/

@[expose] public section
noncomputable section

universe u

namespace ArithCoh.SerreLambda

variable (B : Type u) [CommRing B]

/-- Degree `q` of the recursively constructed complex on `n` equations. -/
def EquationTerm : ℕ → ℕ → Type u
  | 0, 0 => B
  | 0, _ + 1 => PUnit
  | n + 1, 0 => EquationTerm n 0
  | n + 1, q + 1 => EquationTerm n (q + 1) × EquationTerm n q

instance equationTermAddCommGroup : ∀ n q, AddCommGroup (EquationTerm B n q)
  | 0, 0 => inferInstanceAs (AddCommGroup B)
  | n + 1, 0 => equationTermAddCommGroup n 0
  | 0, _ + 1 => inferInstanceAs (AddCommGroup PUnit)
  | n + 1, q + 1 => by
      letI := equationTermAddCommGroup n (q + 1)
      letI := equationTermAddCommGroup n q
      exact inferInstanceAs (AddCommGroup (EquationTerm B n (q + 1) × EquationTerm B n q))

instance equationTermModule : ∀ n q, Module B (EquationTerm B n q)
  | 0, 0 => inferInstanceAs (Module B B)
  | n + 1, 0 => equationTermModule n 0
  | 0, _ + 1 => inferInstanceAs (Module B PUnit)
  | n + 1, q + 1 => by
      letI := equationTermModule n (q + 1)
      letI := equationTermModule n q
      exact inferInstanceAs (Module B (EquationTerm B n (q + 1) × EquationTerm B n q))

instance equationTermFree : ∀ n q, Module.Free B (EquationTerm B n q)
  | 0, 0 => inferInstanceAs (Module.Free B B)
  | n + 1, 0 => equationTermFree n 0
  | 0, _ + 1 => inferInstanceAs (Module.Free B PUnit)
  | n + 1, q + 1 => by
      letI := equationTermFree n (q + 1)
      letI := equationTermFree n q
      exact inferInstanceAs (Module.Free B (EquationTerm B n (q + 1) × EquationTerm B n q))

instance equationTermFinite : ∀ n q, Module.Finite B (EquationTerm B n q)
  | 0, 0 => inferInstanceAs (Module.Finite B B)
  | n + 1, 0 => equationTermFinite n 0
  | 0, _ + 1 => inferInstanceAs (Module.Finite B PUnit)
  | n + 1, q + 1 => by
      letI := equationTermFinite n (q + 1)
      letI := equationTermFinite n q
      exact inferInstanceAs (Module.Finite B (EquationTerm B n (q + 1) × EquationTerm B n q))

/-- Termination is proved, rather than a property of a requested finite prefix. -/
theorem equationTerm_subsingleton : ∀ n q, n < q → Subsingleton (EquationTerm B n q)
  | _, 0, h => False.elim (Nat.not_lt_zero _ h)
  | 0, _ + 1, _ => inferInstanceAs (Subsingleton PUnit)
  | n + 1, q + 1, h => by
      have h' : n < q := Nat.lt_of_succ_lt_succ h
      letI := equationTerm_subsingleton n (q + 1) (Nat.lt_trans h' (Nat.lt_succ_self q))
      letI := equationTerm_subsingleton n q h'
      exact inferInstanceAs (Subsingleton (EquationTerm B n (q + 1) × EquationTerm B n q))

variable {B}

/-- The actual signed differential after adjoining the final equation. -/
def equationDifferential : ∀ {n}, (Fin n → B) → ∀ q,
    EquationTerm B n (q + 1) →ₗ[B] EquationTerm B n q
  | 0, _, _ => 0
  | n + 1, f, 0 =>
      (equationDifferential (fun j => f j.castSucc) 0).comp (LinearMap.fst B (EquationTerm B n 1) (EquationTerm B n 0)) +
        f (Fin.last n) • LinearMap.snd B (EquationTerm B n 1) (EquationTerm B n 0)
  | n + 1, f, q + 1 =>
      ((equationDifferential (fun j => f j.castSucc) (q + 1)).comp
          (LinearMap.fst B (EquationTerm B n (q + 2)) (EquationTerm B n (q + 1))) +
            f (Fin.last n) • LinearMap.snd B (EquationTerm B n (q + 2)) (EquationTerm B n (q + 1))).prod
        (-((equationDifferential (fun j => f j.castSucc) q).comp (LinearMap.snd B (EquationTerm B n (q + 2)) (EquationTerm B n (q + 1)))))

@[simp] theorem equationDifferential_zero (f : Fin 0 → B) (q : ℕ)
    (x : EquationTerm B 0 (q + 1)) : equationDifferential f q x = 0 := rfl

@[simp] theorem equationDifferential_succ_zero {n : ℕ} (f : Fin (n + 1) → B)
    (x : EquationTerm B n 1) (y : EquationTerm B n 0) :
    equationDifferential f 0 (x, y) =
      equationDifferential (fun j => f j.castSucc) 0 x + f (Fin.last n) • y := rfl

@[simp] theorem equationDifferential_succ_succ {n q : ℕ} (f : Fin (n + 1) → B)
    (x : EquationTerm B n (q + 2)) (y : EquationTerm B n (q + 1)) :
    equationDifferential f (q + 1) (x, y) =
      (equationDifferential (fun j => f j.castSucc) (q + 1) x + f (Fin.last n) • y,
        -equationDifferential (fun j => f j.castSucc) q y) := rfl

/-- The negative sign in the lower summand cancels the mixed terms. -/
theorem equationDifferential_squared : ∀ {n} (f : Fin n → B) (q : ℕ)
    (x : EquationTerm B n (q + 2)),
    equationDifferential f q (equationDifferential f (q + 1) x) = 0 := by
  intro n
  induction n with
  | zero => intro f q x; simp
  | succ n ih =>
    intro f q x
    rcases x with ⟨x, y⟩
    cases q with
    | zero => simp [ih, map_add, map_smul, smul_eq_mul]
    | succ q =>
      apply Prod.ext
      · simp [ih, map_add, map_smul]
      · simp [ih]

end ArithCoh.SerreLambda
