module
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CompletionCompactType

section Field
variable {K : Type*} [Field K] (a z w s : K)

theorem quotient_conic (hz : z ≠ 0) (hw : w^2 = 1 + z^4) :
    (z + 1/z)^2 - (w/z)^2 = 2 := by
  field_simp
  linear_combination -hw

theorem quotient_parameter_invariant (hz : z ≠ 0) :
    1/z + 1/(1/z) + (w/z^2)/(1/z) = z + 1/z + w/z := by
  field_simp
  ring

theorem conic_parametrization (hs : s ≠ 0) (h2 : (2 : K) ≠ 0) :
    ((s + 2/s)/2)^2 - ((s - 2/s)/2)^2 = 2 ∧
    (s + 2/s)/2 + (s - 2/s)/2 = s := by
  constructor <;> field_simp <;> ring

/-- Cleared quotient relations; no assertion of good reduction is made here. -/
theorem elliptic_quotient_minus (hw : w^2 = 1 + z^4) :
    (w+2*a*(1+z+z^2))^2 - (1+2*a^2)*(1+z)^4 +
      4*(1+z)^2*(z-a*w) - 2*(z-a*w)^2 = 0 := by
  linear_combination (1-2*a^2)*hw

theorem elliptic_quotient_plus (hw : w^2 = 1 + z^4) :
    (w-2*a*(1-z+z^2))^2 - (1+2*a^2)*(1-z)^4 -
      4*(1-z)^2*(z-a*w) - 2*(z-a*w)^2 = 0 := by
  linear_combination (1-2*a^2)*hw
end Field

section Ring
variable {R : Type*} [CommRing R]
theorem cubic_discriminant (a : R) (e : R) (he : e^2 = 1) :
    16*(8*(1-2*a^2))^2*((e*8)^2-4*(8*(1-2*a^2))) =
      2^15*(1+2*a^2)*(1-2*a^2)^2 := by
  linear_combination 65536*(1-2*a^2)^2*he

theorem cubic_c4 (a e : R) (he : e^2 = 1) :
    16*((e*8)^2-3*(8*(1-2*a^2))) = 2^7*(5+6*a^2) := by
  linear_combination 1024*he

theorem zero_discriminant : (-64 : R)*(-4)^3 = 2^12 := by ring

noncomputable def tau : Matrix (Fin 3) (Fin 3) R := !![-1,0,0; 0,1,0; 0,0,-1]
noncomputable def sigma : Matrix (Fin 3) (Fin 3) R := !![0,0,-1; 0,-1,0; -1,0,0]
noncomputable def pullback : Matrix (Fin 3) (Fin 3) R := !![0,1,-1; 2,0,0; 0,-1,-1]

theorem residue_involutions : tau (R := R)*tau = 1 ∧ sigma (R := R)*sigma = 1 ∧
    tau (R := R)*sigma = sigma*tau := by
  constructor
  · ext i j; fin_cases i <;> fin_cases j <;> simp [tau, Matrix.mul_apply, Fin.sum_univ_succ]
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [tau, sigma, Matrix.mul_apply, Fin.sum_univ_succ]

theorem residue_character_sum : (1 : Matrix (Fin 3) (Fin 3) R) + tau + sigma + tau*sigma = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [tau, sigma]

theorem residue_norm_sum :
    ((1 : Matrix (Fin 3) (Fin 3) R)+tau)+(1+sigma)+(1+tau*sigma) = 2 • 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [tau, sigma]

theorem pullback_det : (pullback (R := R)).det = 4 := by
  simp [pullback, Matrix.det_fin_three]; ring
end Ring
end ArithCoh.Parshin.CompletionCompactType
