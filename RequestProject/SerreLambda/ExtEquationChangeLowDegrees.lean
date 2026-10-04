module

public import RequestProject.SerreLambda.RegularSequenceExactness
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
public import Mathlib.LinearAlgebra.Pi

/-!
# The actual equation resolution in exterior degrees zero and one

These maps retain the existing recursive `EquationTerm` and its differential.
The degree-one coordinates append the last equation in the last coordinate,
so the first differential is contraction by the actual equation functional.
No all-degree adapter, top-orientation comparison, or Ext transition theorem
is asserted here. Those require the left-wedge splitting in higher degrees.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda.ExtEquationChange

variable (B : Type*) [CommRing B]

/-- Degree one of the existing recursive equation complex, in equation order.
The inverse retains both actual summands at every recursive step. -/
def equationOneEquiv : ∀ n, EquationTerm B n 1 ≃ₗ[B] (Fin n → B)
  | 0 => by
      letI := equationTerm_subsingleton B 0 1 (by omega)
      exact LinearEquiv.ofSubsingleton _ _
  | n + 1 =>
    { toFun := fun z => Fin.snoc (equationOneEquiv n z.1) (equationZeroEquiv B n z.2)
      invFun := fun v => ((equationOneEquiv n).symm (Fin.init v),
        (equationZeroEquiv B n).symm (v (Fin.last n)))
      left_inv := fun z => by simp
      right_inv := fun v => by simp
      map_add' := fun x y => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, Pi.add_apply]
          change equationZeroEquiv B n (x.2 + y.2) = _
          exact (equationZeroEquiv B n).map_add _ _
        · simp only [Fin.snoc_castSucc, Pi.add_apply]
          change equationOneEquiv n (x.1 + y.1) j = _
          exact congrFun ((equationOneEquiv n).map_add x.1 y.1) j
      map_smul' := fun r x => by
        ext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp only [Fin.snoc_last, Pi.smul_apply, RingHom.id_apply]
          change equationZeroEquiv B n (r • x.2) = _
          exact (equationZeroEquiv B n).map_smul r x.2
        · simp only [Fin.snoc_castSucc, Pi.smul_apply, RingHom.id_apply]
          change equationOneEquiv n (r • x.1) j = _
          exact congrFun ((equationOneEquiv n).map_smul r x.1) j }

@[simp] theorem equationOneEquiv_succ_castSucc (n : ℕ)
    (x : EquationTerm B n 1) (y : EquationTerm B n 0) (j : Fin n) :
    equationOneEquiv B (n + 1) (x, y) j.castSucc = equationOneEquiv B n x j := by
  simp [equationOneEquiv]

@[simp] theorem equationOneEquiv_succ_last (n : ℕ)
    (x : EquationTerm B n 1) (y : EquationTerm B n 0) :
    equationOneEquiv B (n + 1) (x, y) (Fin.last n) = equationZeroEquiv B n y := by
  simp [equationOneEquiv]

variable {B}

/-- The linear functional whose values on the ordered coordinate vectors
are the given equations, with no quotient or regularity assumption. -/
def equationFunctional {n : ℕ} (f : Fin n → B) : (Fin n → B) →ₗ[B] B :=
  ∑ i, f i • LinearMap.proj i

@[simp] theorem equationFunctional_apply {n : ℕ} (f : Fin n → B) (v : Fin n → B) :
    equationFunctional f v = ∑ i, f i * v i := by
  simp [equationFunctional, smul_eq_mul]

/-- The actual first differential is evaluation against the equation family,
proved from its existing recursive definition. -/
theorem equationBoundary_eq_functional : ∀ {n} (f : Fin n → B)
    (x : EquationTerm B n 1),
    equationBoundary f x = equationFunctional f (equationOneEquiv B n x) := by
  intro n
  induction n with
  | zero =>
      intro f x
      simp [equationBoundary, equationDifferential, equationFunctional]
  | succ n ih =>
      intro f x
      rcases x with ⟨x, y⟩
      rw [equationBoundary_succ, ih, equationFunctional_apply,
        equationFunctional_apply, Fin.sum_univ_castSucc]
      simp

/-- The actual degree-zero adapter to the zeroth exterior power. -/
def equationZeroExteriorEquiv (B : Type*) [CommRing B] (n : ℕ) :
    EquationTerm B n 0 ≃ₗ[B] (⋀[B]^0 (Fin n → B)) :=
  (equationZeroEquiv B n).trans (exteriorPower.zeroEquiv B (Fin n → B)).symm

/-- The actual degree-one adapter uses the proved equation-order coordinates. -/
def equationOneExteriorEquiv (B : Type*) [CommRing B] (n : ℕ) :
    EquationTerm B n 1 ≃ₗ[B] (⋀[B]^1 (Fin n → B)) :=
  (equationOneEquiv B n).trans (exteriorPower.oneEquiv B (Fin n → B)).symm

@[simp] theorem equationZeroExteriorEquiv_coe (n : ℕ) (x : EquationTerm B n 0) :
    (equationZeroExteriorEquiv B n x : ExteriorAlgebra B (Fin n → B)) =
      algebraMap B (ExteriorAlgebra B (Fin n → B)) (equationZeroEquiv B n x) := by
  simp [equationZeroExteriorEquiv, exteriorPower.zeroEquiv_symm_apply,
    ExteriorAlgebra.ιMulti_zero_apply, Algebra.smul_def]

@[simp] theorem equationOneExteriorEquiv_coe (n : ℕ) (x : EquationTerm B n 1) :
    (equationOneExteriorEquiv B n x : ExteriorAlgebra B (Fin n → B)) =
      ExteriorAlgebra.ι B (equationOneEquiv B n x) := by
  simp [equationOneExteriorEquiv, exteriorPower.oneEquiv_symm_apply,
    ExteriorAlgebra.ιMulti_succ_apply, ExteriorAlgebra.ιMulti_zero_apply]

/-- The first differential agrees with Mathlib's actual left contraction
on the exterior algebra, with the zero quadratic form. -/
theorem equationDifferential_zero_eq_contractLeft {n : ℕ} (f : Fin n → B)
    (x : EquationTerm B n 1) :
    (equationZeroExteriorEquiv B n (equationDifferential f 0 x) :
        ExteriorAlgebra B (Fin n → B)) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm B (Fin n → B)))
        (equationFunctional f) (equationOneExteriorEquiv B n x) := by
  rw [equationZeroExteriorEquiv_coe, equationOneExteriorEquiv_coe,
    CliffordAlgebra.contractLeft_ι]
  exact congrArg (algebraMap B (ExteriorAlgebra B (Fin n → B)))
    (equationBoundary_eq_functional f x)

end ArithCoh.SerreLambda.ExtEquationChange
