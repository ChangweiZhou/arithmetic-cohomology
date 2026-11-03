module
public import RequestProject.Parshin.CianiSkeletalAudit.Skeleton
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CianiSkeletalAudit

/-- Character signs on the three distinct order-two covering subgroups. -/
def characterSign (i j : Fin 3) : ℝ := if i = j then 1 else -1

/-- An orientation-preserving fixed edge forces the other real-character
flows to vanish. No residue-field characteristic enters this argument. -/
theorem character_fixed_edge {E : Type*} (act : Fin 3 → E → E)
    (b : Fin 3 → E → ℝ)
    (heigen : ∀ i j e, b j (act i e) = characterSign i j * b j e)
    (i : Fin 3) (e : E) (hfix : act i e = e) :
    ∀ j, j ≠ i → b j e = 0 := by
  intro j hj
  have h := heigen i j e
  rw [hfix] at h
  have hij : i ≠ j := Ne.symm hj
  simp only [characterSign, if_neg hij, neg_one_mul] at h
  linarith

theorem character_edge_budget {E : Type*} (act : Fin 3 → E → E)
    (b : Fin 3 → E → ℝ)
    (heigen : ∀ i j e, b j (act i e) = characterSign i j * b j e)
    (hsmall : ∀ i e, (b i e)^2 ≤ 1 ∨ (b i e)^2 = 4)
    (hdegree : ∀ i e, (b i e)^2 = 4 → act i e = e) (e : E) :
    ∑ i, (b i e)^2 ≤ 4 := by
  apply edge_budget (fun i => b i e) (fun i => hsmall i e)
  intro i hi
  exact character_fixed_edge act b heigen i e (hdegree i e hi)

/-- Exact count of the archive's finite signed patterns, kernel evaluated. -/
def signedPattern (v : Fin 3 → Fin 5) : Fin 3 → ℤ := fun i => (v i : ℤ)-2

instance (v : Fin 3 → Fin 5) : Decidable (Admissible (signedPattern v)) :=
  inferInstanceAs (Decidable ((_ : Prop) ∧ (_ : Prop)))

theorem signed_pattern_count :
    (Finset.univ.filter (fun v : Fin 3 → Fin 5 => Admissible (signedPattern v))).card = 33 := by
  decide
end ArithCoh.Parshin.CianiSkeletalAudit
