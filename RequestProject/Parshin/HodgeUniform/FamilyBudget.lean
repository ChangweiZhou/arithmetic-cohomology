import RequestProject.Parshin.HodgePatch.C3Arithmetic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

set_option autoImplicit false
set_option maxHeartbeats 0
noncomputable section
namespace ArithCoh.Parshin.HodgeUniform

/-- The actual log-Gram bound supplies the height bound, including a fixed
comparison error. No geometric identification is hidden in a new structure. -/
theorem height_from_gram {k c G h CH : ℝ} (hk : 0 < k) (hc : 0 < c)
    (hGram : c/k^8 ≤ G) (hcomparison : h+(1/2)*Real.log G ≤ CH) :
    h ≤ 4*Real.log k-(1/2)*Real.log c+CH := by
  have hp : 0 < c/k^8 := by positivity
  have hl := Real.log_le_log hp hGram
  rw [Real.log_div (ne_of_gt hc) (by positivity),Real.log_pow] at hl
  norm_num at hl
  linarith

/-- General fixed-family budget with explicit errors, from the standard
Noether and Wilms inputs. This does not construct a stable comparison model. -/
theorem family_gap {a n H h W D δ CH CD : ℝ}
    (hh : h ≤ a*H+CH) (hD : n*H-CD ≤ D)
    (hNoether : 12*h=W+D+δ-12*Real.log (2*Real.pi))
    (hWilms : -6*Real.log (2*Real.pi^4)<δ) :
    W-3*D < 4*(3*a-n)*H+12*CH+4*CD+18*Real.log 2+36*Real.log Real.pi := by
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hWilms
  rw [Real.log_mul (by norm_num) (ne_of_gt Real.pi_pos)] at hNoether
  norm_num at hWilms
  nlinarith only [hh,hD,hNoether,hWilms]

/-- Uniform eighth-round slope, even with the weaker one-box constant.
The boundary lower bound and arithmetic comparison are explicit obligations. -/
theorem integer_family_gap {k c G h W D δ CH CD : ℝ}
    (hk : 0 < k) (hc : 0 < c) (hGram : c/k^8 ≤ G)
    (hcomparison : h+(1/2)*Real.log G ≤ CH)
    (hD : 30*Real.log k-CD ≤ D)
    (hNoether : 12*h=W+D+δ-12*Real.log (2*Real.pi))
    (hWilms : -6*Real.log (2*Real.pi^4)<δ) :
    W-3*D < -72*Real.log k-6*Real.log c+12*CH+4*CD+
      18*Real.log 2+36*Real.log Real.pi := by
  have hh := height_from_gram hk hc hGram hcomparison
  have hh' : h ≤ 4*Real.log k+(-(1/2)*Real.log c+CH) := by linarith
  have h := family_gap (a:=4) hh' hD hNoether hWilms
  linarith

/-- A strict negative slope gives a finite explicit height threshold for the
conditional conclusion, equally applicable to integer or rational points. -/
theorem strict_bmy_above_height {a n H W D B : ℝ} (hslope : 3*a<n)
    (hgap : W-3*D < 4*(3*a-n)*H+B)
    (hheight : B/(4*(n-3*a)) ≤ H) : W<3*D := by
  have hd : 0 < 4*(n-3*a) := by linarith
  have ht := (div_le_iff₀ hd).mp hheight
  nlinarith only [hgap,ht]

/-- The ninth-round rational-frame calculation is proved directly from the
Gram growth and denominator; no degree-only height hypothesis is substituted. -/
theorem rational_height_from_gram {u v c G h CH : ℝ} (hv : 0<v) (hc : 0<c)
    (hGram : c/(1+(u/v)^2)^4 ≤ G)
    (hcomparison : h ≤ 4*Real.log v-(1/2)*Real.log G+CH) :
    h ≤ 4*((1/2)*Real.log (u^2+v^2))-(1/2)*Real.log c+CH := by
  have hp : 0 < 1+(u/v)^2 := by positivity
  have hl := Real.log_le_log (by positivity : 0<c/(1+(u/v)^2)^4) hGram
  rw [Real.log_div (ne_of_gt hc) (by positivity),Real.log_pow] at hl
  have he : (1+(u/v)^2)*v^2=u^2+v^2 := by field_simp; ring
  have heLog := congrArg Real.log he
  rw [Real.log_mul (ne_of_gt hp) (by positivity),Real.log_pow] at heLog
  norm_num at hl heLog
  nlinarith only [hl,hcomparison,heLog]

end ArithCoh.Parshin.HodgeUniform
