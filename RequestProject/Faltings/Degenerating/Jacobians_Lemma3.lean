module

public import RequestProject.Faltings.Degenerating.Jacobians_Lemma2

/-!
# §3 graph lemmas (3 of 3): theta characteristics

Lemma 1's conclusion, proved: a square root `M` of `ω` with uniform
2-torsion parity is determined up to translation by a 2-torsion point.
Plus the total-degree identity from the paper's degree data.
-/

-- Every `ThetaData` carries its `CommGroup` as a typeclass instance,
-- so there is a single canonical `CommGroup Θ.P` (the structure field's).
attribute [instance] ThetaData.commGroup

/-- Key step: `M'` with `M'² = ω` differs from `M` by the 2-torsion
    element `M' * M⁻¹`. -/
public theorem ThetaData.exists_twoTorsion_twist (Θ : ThetaData) (M' : Θ.P)
    (hM' : M' * M' = Θ.omega) :
    ∃ t : Θ.P, t * t = 1 ∧ M' = Θ.M * t := by
  refine ⟨M' * Θ.M⁻¹, ?_, ?_⟩
  · have h1 : (M' * Θ.M⁻¹) * (M' * Θ.M⁻¹)
        = (M' * M') * (Θ.M⁻¹ * Θ.M⁻¹) := by
      rw [mul_mul_mul_comm]
    rw [h1, hM', ← mul_inv, Θ.sqM, mul_inv_cancel]
  · rw [← mul_assoc, mul_comm Θ.M M', mul_assoc, mul_inv_cancel, mul_one]

/-- Lemma 1 (§3, conclusion): the theta characteristic is unique up to
    translation by elements of `G[2]`. -/
public theorem ThetaData.unique_up_to_twoTorsion (Θ : ThetaData) (M' : Θ.P)
    (hM' : M' * M' = Θ.omega)
    (_hpar' : ∀ t : Θ.P, t * t = 1 → Θ.par (M' * t) = Θ.par M') :
    ∃ t : Θ.P, t * t = 1 ∧ M' = Θ.M * t :=
  Θ.exists_twoTorsion_twist M' hM'

/-- Total degree of `M` on `C^Q` from the paper's degree data:
    `Σ gᵥ − |V| + |E|`. -/
public theorem ThetaDegrees.totalDegM (Δ : DegenerationData) [Fintype Δ.V] [Fintype Δ.E]
    (compGenus : Δ.V → ℕ)
    (Θd : ThetaDegrees Δ compGenus) :
    ∑ x : Δ.V ⊕ Δ.E, Θd.degM x
      = (∑ v : Δ.V, (compGenus v : ℤ)) - (Fintype.card Δ.V : ℤ)
        + (Fintype.card Δ.E : ℤ) := by
  rw [Fintype.sum_sum_type Θd.degM]
  simp_rw [Θd.degM_vert, Θd.degM_edge]
  rw [Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
