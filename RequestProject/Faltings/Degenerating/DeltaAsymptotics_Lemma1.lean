module

public import RequestProject.Faltings.Degenerating.DeltaAsymptotics_Defs
public import RequestProject.Faltings.Degenerating.LocalDiscriminants

/-!
# Theorem 7 in local-discriminant coordinates (Faltings 2021, p. 83)

The sibling's `Theorem7Data` is stated in `s`-coordinates (`s : E → ℝ`).
The paper's Theorem 7 is about `δ(C_s)` as the curve degenerates, i.e. as
`|t_e| → 0`. Here we transport the asymptotic to the local discriminants:
with `s_e = -log|t_e|`, `δ` viewed as a function of the `t_e` is asymptotic
to Theorem 7's RHS in the same coordinates. PROVED by transport.
-/

@[expose] public noncomputable section

namespace ArithCoh.Faltings.Degenerating

open scoped BigOperators

/-- `s`-parameters from local discriminants: `s_e = -log|t_e|`. -/
noncomputable def discToSParam {E : Type*} [Fintype E] (t : E → ℝ) : E → ℝ :=
  fun e => -Real.log (t e)

/-- `δ` as a function of the local discriminants `t_e = |t_e|`. -/
noncomputable def deltaOfDisc {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (d : FaltingsDeltaData inp) (t : E → ℝ) : ℝ :=
  d.deltaOf (discToSParam t)

/-- Theorem 7's RHS in discriminant coordinates. -/
noncomputable def thm7RHS_disc {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (d : FaltingsDeltaData inp) (t : E → ℝ) : ℝ :=
  thm7RHS inp gd d (discToSParam t)

/-- The discriminant-coordinate parameters satisfy the sibling's `2 ≤ s_e`
    once `|t_e| ≤ e^{-2}`. -/
theorem discToSParam_ge {E : Type*} [Fintype E]
    (t : E → ℝ) (ht : ∀ e, 0 < t e ∧ t e ≤ Real.exp (-2)) (e : E) :
    2 ≤ discToSParam t e := by
  obtain ⟨hpos, hsmall⟩ := ht e
  unfold discToSParam
  have h1 : Real.log (t e) ≤ Real.log (Real.exp (-2)) :=
    Real.log_le_log hpos hsmall
  rw [Real.log_exp] at h1
  linarith

/-- Transport of Theorem 7 to local-discriminant coordinates. PROVED:
    for `|t_e| ≤ e^{-2}`, `δ` is within the paper's constant `C` of the
    discriminant-coordinate RHS. -/
theorem theorem7_disc_coordinates {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E)
    (gd : GraphGreenData inp) (d : FaltingsDeltaData inp)
    (t7 : Theorem7Data inp gd d) :
    ∃ C, 0 ≤ C ∧ ∀ t : E → ℝ, (∀ e, 0 < t e ∧ t e ≤ Real.exp (-2)) →
      |deltaOfDisc inp d t - thm7RHS_disc inp gd d t| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := t7.bound
  exact ⟨C, hC0, fun t ht => hC _ (discToSParam_ge t ht)⟩

/-- The discriminant divisor controls the degeneration: once all
    `|t_e| ≤ e^{-2}`, every `s_e ≥ 2`, so `∑ s_e ≥ 2·|E|`. PROVED. -/
theorem discDivisor_small_forces_large_sParam {E : Type*} [Fintype E]
    (t : E → ℝ) (ht : ∀ e, 0 < t e ∧ t e ≤ Real.exp (-2)) :
    2 * (Fintype.card E : ℝ) ≤ ∑ e, discToSParam t e := by
  have h : ∑ _e : E, (2 : ℝ) ≤ ∑ e, discToSParam t e :=
    Finset.sum_le_sum (fun e _ => discToSParam_ge t ht e)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  linarith

end ArithCoh.Faltings.Degenerating
