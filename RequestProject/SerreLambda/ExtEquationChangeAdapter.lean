module

public import RequestProject.SerreLambda.ExtEquationChangeExteriorSplit
public import RequestProject.SerreLambda.RegularSequenceHom

/-!
# The exterior adapter of the existing equation resolution

The equivalences are recursive on the existing terms, using the concrete
left-wedge splitting. The existing differential is identified with actual
exterior contraction; no replacement equation complex is introduced.
-/

@[expose] public section
noncomputable section

namespace ArithCoh.SerreLambda.ExtEquationChange

variable (B : Type*) [CommRing B]

theorem exteriorZeroRank_subsingleton (q : ℕ) :
    Subsingleton (⋀[B]^(q + 1) (Fin 0 → B)) := by
  have h : (ExteriorAlgebra.ι B : (Fin 0 → B) →ₗ[B]
      ExteriorAlgebra B (Fin 0 → B)).range = ⊥ := by
    apply LinearMap.range_eq_bot.mpr
    apply LinearMap.ext
    intro v
    rw [Subsingleton.elim v 0, map_zero]
    rfl
  have hp : (⋀[B]^(q + 1) (Fin 0 → B)) = ⊥ := by
    change _ ^ (q + 1) = _
    rw [h]
    exact zero_pow (Nat.succ_ne_zero q)
  rw [hp]
  infer_instance

/-- The actual recursive term is identified with the corresponding exterior
power by the explicit last-coordinate splitting, including empty terms. -/
def equationExteriorEquiv : ∀ n q, EquationTerm B n q ≃ₗ[B] (⋀[B]^q (Fin n → B))
  | 0, 0 => equationZeroExteriorEquiv B 0
  | 0, q + 1 => by
      letI := equationTerm_subsingleton B 0 (q + 1) (Nat.zero_lt_succ q)
      letI := exteriorZeroRank_subsingleton B q
      exact LinearEquiv.ofSubsingleton _ _
  | n + 1, 0 => equationZeroExteriorEquiv B (n + 1)
  | n + 1, q + 1 =>
      (LinearEquiv.prodCongr (equationExteriorEquiv n (q + 1))
        (equationExteriorEquiv n q)).trans (exteriorStep B n q)

@[simp] theorem equationExteriorEquiv_zero_coe (n : ℕ) (x : EquationTerm B n 0) :
    (equationExteriorEquiv B n 0 x : ExteriorAlgebra B (Fin n → B)) =
      algebraMap B (ExteriorAlgebra B (Fin n → B)) (equationZeroEquiv B n x) := by
  cases n <;> exact equationZeroExteriorEquiv_coe _ _

@[simp] theorem equationExteriorEquiv_succ_coe (n q : ℕ)
    (x : EquationTerm B n (q + 1)) (y : EquationTerm B n q) :
    (equationExteriorEquiv B (n + 1) (q + 1) (x, y) :
        ExteriorAlgebra B (Fin (n + 1) → B)) =
      ExteriorAlgebra.map (coordinateInclusion B n) (equationExteriorEquiv B n (q + 1) x) +
        ExteriorAlgebra.ι B (lastVector B n) *
          ExteriorAlgebra.map (coordinateInclusion B n) (equationExteriorEquiv B n q y) := by
  exact exteriorStepForward_coe B n q _ _

variable {B}

@[simp] theorem equationFunctional_inclusion {n : ℕ} (f : Fin (n + 1) → B) :
    (equationFunctional f).comp (coordinateInclusion B n) =
      equationFunctional (fun j => f j.castSucc) := by
  ext v
  simp [equationFunctional_apply, coordinateInclusion, Fin.sum_univ_castSucc]

@[simp] theorem equationFunctional_lastVector {n : ℕ} (f : Fin (n + 1) → B) :
    equationFunctional f (lastVector B n) = f (Fin.last n) := by
  simp [equationFunctional_apply, lastVector, Pi.single_apply]

/-- The actual recursive differential is left contraction by its ordered
equation functional in every degree. -/
theorem equationExteriorEquiv_differential : ∀ {n} (f : Fin n → B) (q : ℕ)
    (x : EquationTerm B n (q + 1)),
    (equationExteriorEquiv B n q (equationDifferential f q x) :
        ExteriorAlgebra B (Fin n → B)) =
      exteriorContract (equationFunctional f) (equationExteriorEquiv B n (q + 1) x) := by
  intro n
  induction n with
  | zero =>
      intro f q x
      letI := equationTerm_subsingleton B 0 (q + 1) (Nat.zero_lt_succ q)
      rw [Subsingleton.elim x 0]
      simp
  | succ n ih =>
      intro f q x
      rcases x with ⟨x, y⟩
      cases q with
      | zero =>
          rw [equationDifferential_succ_zero, equationExteriorEquiv_zero_coe,
            equationExteriorEquiv_succ_coe]
          simp only [map_add]
          rw [exteriorContract_map,
            CliffordAlgebra.contractLeft_ι_mul, exteriorContract_map,
            equationFunctional_inclusion, equationFunctional_lastVector,
            ← ih (fun j => f j.castSucc) 0 x]
          rw [equationExteriorEquiv_zero_coe, equationExteriorEquiv_zero_coe,
            CliffordAlgebra.contractLeft_algebraMap, map_zero, mul_zero, sub_zero]
          simp [equationZeroEquiv, Algebra.smul_def]
          rfl
      | succ q =>
          rw [equationDifferential_succ_succ, equationExteriorEquiv_succ_coe,
            equationExteriorEquiv_succ_coe]
          simp only [map_add]
          rw [exteriorContract_map,
            CliffordAlgebra.contractLeft_ι_mul, exteriorContract_map,
            equationFunctional_inclusion, equationFunctional_lastVector,
            ← ih (fun j => f j.castSucc) (q + 1) x,
            ← ih (fun j => f j.castSucc) q y]
          simp only [map_add, map_smul, map_neg, Submodule.coe_add,
            Submodule.coe_smul, Submodule.coe_neg, mul_neg, sub_eq_add_neg]
          abel

end ArithCoh.SerreLambda.ExtEquationChange
