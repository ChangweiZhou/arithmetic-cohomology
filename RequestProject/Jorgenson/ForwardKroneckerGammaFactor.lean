module

public import Mathlib.NumberTheory.Harmonic.GammaDeriv
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! Source-level actual continuum-row pole coefficient. Both its value and first
variation are derived from the genuine Gamma values and derivatives. -/

@[expose] public noncomputable section

namespace ArithCoh.Jorgenson.ForwardKronecker

def rowGammaFactor (p : ℝ) : ℝ :=
  (2 * Real.sqrt Real.pi) * Real.Gamma (p - 1 / 2) / Real.Gamma p

theorem rowGammaFactor_one : rowGammaFactor 1 = 2 * Real.pi := by
  norm_num [rowGammaFactor, Real.Gamma_one, Real.Gamma_one_half_eq]
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

theorem rowGammaFactor_hasDerivAt_one :
    HasDerivAt rowGammaFactor (-4 * Real.pi * Real.log 2) 1 := by
  have hg : HasDerivAt (fun p : ℝ => Real.Gamma (p - 1 / 2))
      (-Real.sqrt Real.pi * (Real.eulerMascheroniConstant + 2 * Real.log 2)) 1 := by
    have h : HasDerivAt Real.Gamma
        (-Real.sqrt Real.pi * (Real.eulerMascheroniConstant + 2 * Real.log 2))
        ((1 : ℝ) - 1 / 2) := by
      convert Real.hasDerivAt_Gamma_one_half using 1 <;> norm_num
    simpa using h.comp (h := fun p : ℝ => p - 1 / 2) 1
      ((hasDerivAt_id (1 : ℝ)).sub_const (1 / 2))
  change HasDerivAt (fun p : ℝ =>
    (2 * Real.sqrt Real.pi) * Real.Gamma (p - 1 / 2) / Real.Gamma p) _ 1
  apply ((hg.const_mul (2 * Real.sqrt Real.pi)).div Real.hasDerivAt_Gamma_one
    (by simp : Real.Gamma 1 ≠ 0)).congr_deriv
  norm_num [Real.Gamma_one, Real.Gamma_one_half_eq]
  ring_nf
  rw [Real.sq_sqrt Real.pi_pos.le]
  ring

end ArithCoh.Jorgenson.ForwardKronecker
