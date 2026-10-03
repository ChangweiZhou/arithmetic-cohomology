module

public import RequestProject.SerreLambda.RegularSequenceExactness
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Actual Hom cochains of the finite equation resolution

The cochain differential is actual precomposition with the proved signed
equation differential. The recursive top coordinate is explicit. Because the
cone convention adjoins the last generator on the left, its comparison with
the ordered conormal wedge must account for the reversal sign; that comparison
is not asserted in this file.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda

variable (B : Type*) [CommRing B]

/-- The actual B-linear Hom cochains of the finite free equation complex. -/
abbrev EquationHomTerm (n q : ℕ) := Module.Dual B (EquationTerm B n q)

variable {B}

/-- The ordinary cochain differential on Hom from the chain resolution. -/
def equationHomDifferential {n : ℕ} (f : Fin n → B) (q : ℕ) :
    EquationHomTerm B n q →ₗ[B] EquationHomTerm B n (q + 1) :=
  (equationDifferential f q).dualMap

@[simp] theorem equationHomDifferential_apply {n : ℕ} (f : Fin n → B) (q : ℕ)
    (φ : EquationHomTerm B n q) (x : EquationTerm B n (q + 1)) :
    equationHomDifferential f q φ x = φ (equationDifferential f q x) := rfl

theorem equationHomDifferential_squared {n : ℕ} (f : Fin n → B) (q : ℕ)
    (φ : EquationHomTerm B n q) :
    equationHomDifferential f (q + 1) (equationHomDifferential f q φ) = 0 := by
  apply LinearMap.ext
  intro x
  simp only [equationHomDifferential_apply, equationDifferential_squared, map_zero,
    LinearMap.zero_apply]

/-- The degree-zero dual cone differential in actual coproduct coordinates. -/
theorem equationHomDifferential_succ_zero {n : ℕ} (f : Fin (n + 1) → B)
    (φ : EquationHomTerm B n 0) :
    equationHomDifferential f 0 φ =
      (equationHomDifferential (fun j => f j.castSucc) 0 φ).coprod
        (f (Fin.last n) • φ) := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change φ (equationDifferential (fun j => f j.castSucc) 0 x + f (Fin.last n) • y) =
    φ (equationDifferential (fun j => f j.castSucc) 0 x) + f (Fin.last n) • φ y
  rw [map_add, map_smul]

/-- Every positive dual cone differential retains both summands and the
minus sign inherited from the actual chain differential. -/
theorem equationHomDifferential_succ_succ {n q : ℕ} (f : Fin (n + 1) → B)
    (a : EquationHomTerm B n (q + 1)) (b : EquationHomTerm B n q) :
    equationHomDifferential f (q + 1) (a.coprod b) =
      (equationHomDifferential (fun j => f j.castSucc) (q + 1) a).coprod
        (f (Fin.last n) • a - equationHomDifferential (fun j => f j.castSucc) q b) := by
  apply LinearMap.ext
  rintro ⟨x, y⟩
  change a (equationDifferential (fun j => f j.castSucc) (q + 1) x + f (Fin.last n) • y) +
      b (-equationDifferential (fun j => f j.castSucc) q y) =
    a (equationDifferential (fun j => f j.castSucc) (q + 1) x) +
      (f (Fin.last n) • a y - b (equationDifferential (fun j => f j.castSucc) q y))
  rw [map_add, map_smul, map_neg, sub_eq_add_neg, add_assoc]

/-- The Hom complex is actually zero above the prescribed finite length. -/
theorem equationHomTerm_subsingleton (n q : ℕ) (h : n < q) :
    Subsingleton (EquationHomTerm B n q) := by
  letI := equationTerm_subsingleton B n q h
  exact inferInstance

variable (B)

/-- The recursive top term is explicitly a single copy of B. Its recursive
generator order is last-equation-first, inherited from the cone differential. -/
def equationTopEquiv : ∀ n, EquationTerm B n n ≃ₗ[B] B
  | 0 => LinearEquiv.refl B B
  | n + 1 =>
    { toFun := fun z => equationTopEquiv n z.2
      invFun := fun b => (0, (equationTopEquiv n).symm b)
      left_inv := fun z => by
        apply Prod.ext
        · exact (equationTerm_subsingleton B n (n + 1) (Nat.lt_succ_self n)).elim _ _
        · exact (equationTopEquiv n).symm_apply_apply z.2
      right_inv := fun b => (equationTopEquiv n).apply_symm_apply b
      map_add' := fun z z' => (equationTopEquiv n).map_add z.2 z'.2
      map_smul' := fun b z => (equationTopEquiv n).map_smul b z.2 }

/-- The actual recursive top vector; its normalization does not erase the
explicit reversal convention of the equation complex. -/
def equationTopGenerator (n : ℕ) : EquationTerm B n n :=
  (equationTopEquiv B n).symm 1

@[simp] theorem equationTopEquiv_generator (n : ℕ) :
    equationTopEquiv B n (equationTopGenerator B n) = 1 :=
  (equationTopEquiv B n).apply_symm_apply 1

@[simp] theorem equationTopGenerator_succ (n : ℕ) :
    equationTopGenerator B (n + 1) = (0, equationTopGenerator B n) := rfl

/-- The scalar of an actual top Hom cochain is evaluation on the explicit
recursive top vector. -/
def equationTopHomEquiv (n : ℕ) : EquationHomTerm B n n ≃ₗ[B] B :=
  (equationTopEquiv B n).symm.dualMap.trans (LinearMap.ringLmapEquivSelf B B B)

@[simp] theorem equationTopHomEquiv_apply (n : ℕ) (φ : EquationHomTerm B n n) :
    equationTopHomEquiv B n φ = φ (equationTopGenerator B n) := rfl

/-- Every actual top Hom cochain is a cocycle, because the next term is zero. -/
theorem equationHomDifferential_top (n : ℕ) (f : Fin n → B)
    (φ : EquationHomTerm B n n) : equationHomDifferential f n φ = 0 := by
  exact (equationHomTerm_subsingleton n (n + 1) (Nat.lt_succ_self n)).elim _ _

variable {B}

/-- The scalar top coboundary obtained by applying the actual Hom
differential, not an ideal chosen as a surrogate for that differential. -/
def equationTopCoboundary {n : ℕ} (f : Fin (n + 1) → B) :
    EquationHomTerm B (n + 1) n →ₗ[B] B :=
  (equationTopHomEquiv B (n + 1)).toLinearMap.comp (equationHomDifferential f n)

@[simp] theorem equationTopCoboundary_apply {n : ℕ} (f : Fin (n + 1) → B)
    (φ : EquationHomTerm B (n + 1) n) :
    equationTopCoboundary f φ =
      φ (equationDifferential f n (equationTopGenerator B (n + 1))) := rfl

end ArithCoh.SerreLambda
