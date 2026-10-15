module

public import RequestProject.Faltings.Degenerating.Setup

/-!
# Local discriminants (Faltings 2021, §3)

At the node for `e ∈ E`, the semistable family `C → S` has local equation
`u_e·v_e = t_e`; `t_e` (well defined up to units on `S`) is the **local
discriminant** of the singularity. The sibling's `DegenerationInput` stores
`logmod e = log|t_e| < 0`; here we recover the absolute value `|t_e|`
itself, its basic theory (`s_e = -log|t_e|`, `|t_e| = e^{-s_e}`), and the
discriminant divisor `∏_e |t_e|`.
-/

@[expose] public noncomputable section

namespace ArithCoh.Faltings.Degenerating

open scoped BigOperators

/-- `|t_e|`, the absolute value of the local discriminant at the `e`-node. -/
noncomputable def localDiscAbs {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E) (e : E) : ℝ :=
  Real.exp (inp.logmod e)

/-- `logmod e = log|t_e|`. -/
theorem logmod_eq_log_localDiscAbs {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E) (e : E) :
    inp.logmod e = Real.log (localDiscAbs inp e) := by
  unfold localDiscAbs
  rw [Real.log_exp]

theorem localDiscAbs_pos {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E) (e : E) :
    0 < localDiscAbs inp e :=
  Real.exp_pos _

theorem localDiscAbs_lt_one {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E) (e : E) :
    localDiscAbs inp e < 1 := by
  unfold localDiscAbs
  rw [Real.exp_lt_one_iff]
  exact inp.hlog e

/-- `s_e = -log|t_e|`: the sibling's `sParam` is exactly this. -/
theorem sParam_eq_neg_log_localDiscAbs {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E) (e : E) :
    sParam inp e = -Real.log (localDiscAbs inp e) := by
  unfold sParam localDiscAbs
  rw [Real.log_exp]

/-- `|t_e| = e^{-s_e}` (paper p. 83). -/
theorem localDiscAbs_eq_exp_neg_sParam {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E) (e : E) :
    localDiscAbs inp e = Real.exp (-sParam inp e) := by
  rw [sParam_eq_neg_log_localDiscAbs]
  rw [neg_neg]
  exact (Real.exp_log (localDiscAbs_pos inp e)).symm

/-- Small discriminant ↔ large parameter: `|t_e| ≤ e^{-2} ↔ 2 ≤ s_e`. -/
theorem small_disc_iff {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E) (e : E) :
    localDiscAbs inp e ≤ Real.exp (-2) ↔ 2 ≤ sParam inp e := by
  rw [localDiscAbs_eq_exp_neg_sParam, Real.exp_le_exp]
  constructor <;> intro h <;> linarith

/-- The discriminant divisor `∏_e |t_e|` (paper §3: "The divisor D is the
    zero set of the product of the `t_e`"). -/
noncomputable def discDivisor {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E) : ℝ :=
  ∏ e, localDiscAbs inp e

/-- `log(∏_e |t_e|) = Σ_e log|t_e|`. -/
theorem log_discDivisor {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E) :
    Real.log (discDivisor inp) = ∑ e, inp.logmod e := by
  unfold discDivisor localDiscAbs
  rw [Real.log_prod (fun e _ => ne_of_gt (Real.exp_pos _))]
  apply Finset.sum_congr rfl
  intro e _
  rw [Real.log_exp]

/-- `log(∏_e |t_e|) = -Σ_e s_e`. -/
theorem log_discDivisor_eq_neg_sum_sParam {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] [DecidableEq E] (inp : DegenerationInput V E) :
    Real.log (discDivisor inp) = -∑ e, sParam inp e := by
  rw [log_discDivisor inp]
  have h : ∑ e, sParam inp e = -∑ e, inp.logmod e := by
    simp only [sParam, Finset.sum_neg_distrib]
  linarith

end ArithCoh.Faltings.Degenerating
