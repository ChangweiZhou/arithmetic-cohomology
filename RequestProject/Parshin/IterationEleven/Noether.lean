import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.IterationEleven

/-- Exact cancellation, retaining the normalization constant C. In the
repository's arithmetic Noether convention C = -12 log(2π). No actual
Hodge or delta asymptotic is postulated by the definition of an error. -/
theorem noether_error_identity (h W D delta C L Q : ℝ)
    (hN : 12*h=W+D+delta+C) :
    W-3*D+L/3+C =
      12*(h-(L/3-Q/2))-4*(D-L/2)-(delta-(7*L/3-6*Q)) := by
  linarith

/-- A uniform remainder estimate from three independently bounded errors.
The assumptions expose the unresolved geometric and analytic comparisons. -/
theorem noether_error_bound (h W D delta C L Q EH ED EF : ℝ)
    (hN : 12*h=W+D+delta+C)
    (hh : |h-(L/3-Q/2)|≤EH) (hd : |D-L/2|≤ED)
    (hf : |delta-(7*L/3-6*Q)|≤EF) :
    |W-3*D+L/3+C| ≤ 12*EH+4*ED+EF := by
  rw [noether_error_identity h W D delta C L Q hN]
  obtain ⟨hh₁,hh₂⟩ := abs_le.mp hh
  obtain ⟨hd₁,hd₂⟩ := abs_le.mp hd
  obtain ⟨hf₁,hf₂⟩ := abs_le.mp hf
  apply abs_le.mpr
  constructor <;> linarith

theorem eventual_strict_saving (h W D delta C L Q EH ED EF : ℝ)
    (hN : 12*h=W+D+delta+C)
    (hh : |h-(L/3-Q/2)|≤EH) (hd : |D-L/2|≤ED)
    (hf : |delta-(7*L/3-6*Q)|≤EF)
    (hL : 3*(12*EH+4*ED+EF+|C|)<L) : W<3*D := by
  have hu := (abs_le.mp (noether_error_bound h W D delta C L Q EH ED EF hN hh hd hf)).2
  have hc := neg_abs_le C
  linarith

end ArithCoh.Parshin.IterationEleven
