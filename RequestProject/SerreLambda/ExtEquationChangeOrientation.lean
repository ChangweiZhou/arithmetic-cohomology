module

public import RequestProject.SerreLambda.ExtEquationChangeAdapter
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Nat.Choose.Basic

/-!
# Orientation of the actual recursive top equation vector

The sign is derived from the adapter's repeated left insertion of the last
basis vector. No top-degree equivalence is selected independently.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda.ExtEquationChange

variable {B : Type*} [CommRing B]

theorem exterior_ιMulti_last {n q : ℕ} (v : Fin (q + 1) → (Fin n → B)) :
    ExteriorAlgebra.ιMulti B (q + 1) v =
      ExteriorAlgebra.ιMulti B q (fun j => v j.castSucc) *
        ExteriorAlgebra.ι B (v (Fin.last q)) := by
  simp only [ExteriorAlgebra.ιMulti_apply, List.ofFn_succ', List.prod_concat]

/-- Moving a vector past an actual product of q degree-one vectors produces
q minus signs. This is proved from exterior anticommutativity. -/
theorem exterior_ι_move {n : ℕ} (v : Fin n → B) : ∀ q (w : Fin q → (Fin n → B)),
    ExteriorAlgebra.ι B v * ExteriorAlgebra.ιMulti B q w =
      (-1 : B)^q • (ExteriorAlgebra.ιMulti B q w * ExteriorAlgebra.ι B v) := by
  intro q
  induction q with
  | zero => intro w; simp
  | succ q ih =>
      intro w
      have hs : ExteriorAlgebra.ι B v * ExteriorAlgebra.ι B (w 0) =
          -(ExteriorAlgebra.ι B (w 0) * ExteriorAlgebra.ι B v) :=
        eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)
      rw [ExteriorAlgebra.ιMulti_succ_apply, ← mul_assoc, hs, neg_mul, mul_assoc, ih]
      simp [pow_succ, mul_smul_comm, mul_assoc]

variable (B)

@[simp] theorem coordinateInclusion_basis (n : ℕ) (i : Fin n) :
    coordinateInclusion B n (Pi.basisFun B (Fin n) i) =
      Pi.basisFun B (Fin (n + 1)) i.castSucc := by
  ext k
  refine Fin.lastCases ?_ (fun j => ?_) k <;>
    simp [coordinateInclusion, Pi.basisFun_apply, Pi.single_apply, Fin.castSucc_ne_last]

@[simp] theorem lastVector_basis (n : ℕ) :
    lastVector B n = Pi.basisFun B (Fin (n + 1)) (Fin.last n) := by
  simp [lastVector, Pi.basisFun_apply]

theorem exterior_ordered_succ (n : ℕ) :
    ExteriorAlgebra.ιMulti B (n + 1) (Pi.basisFun B (Fin (n + 1))) =
      ExteriorAlgebra.map (coordinateInclusion B n)
        (ExteriorAlgebra.ιMulti B n (Pi.basisFun B (Fin n))) *
          ExteriorAlgebra.ι B (lastVector B n) := by
  rw [exterior_ιMulti_last, ExteriorAlgebra.map_apply_ιMulti, lastVector_basis]
  congr 2
  funext i
  exact (coordinateInclusion_basis B n i).symm

/-- Actual top orientation, in the binomial form naturally arising from
one left insertion past all previous vectors at each recursive step. -/
theorem equationExteriorEquiv_top_choose : ∀ n,
    (equationExteriorEquiv B n n (equationTopGenerator B n) :
        ExteriorAlgebra B (Fin n → B)) =
      (-1 : B)^(n.choose 2) • ExteriorAlgebra.ιMulti B n (Pi.basisFun B (Fin n)) := by
  intro n
  induction n with
  | zero =>
      rw [equationExteriorEquiv_zero_coe]
      simp [equationTopGenerator, equationTopEquiv, equationZeroEquiv]
  | succ n ih =>
      rw [equationTopGenerator_succ, equationExteriorEquiv_succ_coe]
      simp only [map_zero, Submodule.coe_zero, zero_add]
      rw [ih, map_smul, mul_smul_comm, ExteriorAlgebra.map_apply_ιMulti, exterior_ι_move,
        smul_smul, Nat.choose_succ_succ, Nat.choose_one_right, pow_add]
      rw [mul_comm ((-1 : B)^(n.choose 2)) ((-1 : B)^n)]
      congr 1
      rw [exterior_ordered_succ, ExteriorAlgebra.map_apply_ιMulti]

/-- The reversal factor is proved from the actual recursive implementation. -/
theorem equationExteriorEquiv_top (n : ℕ) :
    (equationExteriorEquiv B n n (equationTopGenerator B n) :
        ExteriorAlgebra B (Fin n → B)) =
      (-1 : B)^(n * (n - 1) / 2) •
        ExteriorAlgebra.ιMulti B n (Pi.basisFun B (Fin n)) := by
  simpa only [Nat.choose_two_right] using equationExteriorEquiv_top_choose B n

end ArithCoh.SerreLambda.ExtEquationChange
