import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.IterationEleven

def numerator (v : ℤ) : ℤ := v*(v-24)^3
def denominator (v : ℤ) : ℤ := v-27

/-- Logarithmic height of the primitive integer pair representing j.
It is not an elliptic Faltings height. -/
noncomputable def projectiveHeight (v : ℤ) : ℝ :=
  Real.log (max |(numerator v : ℝ)| |(denominator v : ℝ)| /
    (Int.gcd (numerator v) (denominator v) : ℝ))

theorem division_certificate (v : ℤ) :
    numerator v-denominator v*(v^3-45*v^2+513*v+27)=729 := by
  unfold numerator denominator
  ring

/-- Uniform cancellation bound, rather than a finite table of gcds. -/
theorem gcd_dvd_729 (v : ℤ) : Int.gcd (numerator v) (denominator v) ∣ 729 := by
  apply Int.gcd_dvd_iff.mpr
  refine ⟨1, -(v^3-45*v^2+513*v+27), ?_⟩
  have h := division_certificate v
  change (729:ℤ)=_
  linear_combination -h

theorem reduced_pair_coprime {v : ℤ} (hv : 28≤v) :
    Int.gcd (numerator v / Int.gcd (numerator v) (denominator v))
      (denominator v / Int.gcd (numerator v) (denominator v))=1 := by
  have vp : 0<v := by linarith
  have v24 : 0<v-24 := by linarith
  have np : 0<numerator v := by unfold numerator; positivity
  exact Int.gcd_div_gcd_div_gcd
    (Int.gcd_pos_of_ne_zero_left (denominator v) (ne_of_gt np))

/-- Real inequalities underlying projective height growth of order four. -/
theorem numerator_bounds {v : ℝ} (hv : 28≤v) :
    v^4/343 ≤ v*(v-24)^3 ∧ v*(v-24)^3 ≤ v^4 := by
  have h0 : 0≤v := by linarith
  have h1 : v/7≤v-24 := by linarith
  have h2 : 0≤v/7 := by positivity
  have hlo := pow_le_pow_left₀ h2 h1 3
  have hhi := pow_le_pow_left₀ (by linarith : 0≤v-24) (by linarith : v-24≤v) 3
  have hlo' := mul_le_mul_of_nonneg_left hlo h0
  have hhi' := mul_le_mul_of_nonneg_left hhi h0
  constructor <;> nlinarith

/-- All cancellation factors allowed by the exact gcd certificate yield
the same uniform logarithmic height estimate. -/
theorem log_height_bounds {v g : ℝ} (hv : 28≤v) (hg : 1≤g) (hg' : g≤729) :
    4*Real.log v-Real.log 250047 ≤ Real.log (v*(v-24)^3/g) ∧
    Real.log (v*(v-24)^3/g) ≤ 4*Real.log v := by
  have vp : 0<v := by linarith
  have gp : 0<g := by linarith
  have v24 : 0<v-24 := by linarith
  have ap : 0<v*(v-24)^3 := by positivity
  obtain ⟨hlo,hhi⟩ := numerator_bounds hv
  have low : v^4/250047 ≤ v*(v-24)^3/g := by
    apply (le_div_iff₀ gp).mpr
    nlinarith [mul_le_mul_of_nonneg_left hg' (by positivity : 0≤v^4),
      mul_nonneg (by positivity : 0≤v*(v-24)^3) (by linarith : 0≤729-g)]
  have high : v*(v-24)^3/g ≤ v^4 := by
    apply (div_le_iff₀ gp).mpr
    nlinarith [mul_le_mul_of_nonneg_left hg (by positivity : 0≤v^4)]
  have hloglo := Real.log_le_log (by positivity : 0<v^4/250047) low
  have hloghi := Real.log_le_log (div_pos ap gp) high
  rw [Real.log_div (pow_ne_zero 4 (ne_of_gt vp)) (by norm_num), Real.log_pow] at hloglo
  rw [Real.log_pow] at hloghi
  norm_num at hloglo hloghi
  constructor <;> linarith

theorem projective_height_bounds {v : ℤ} (hv : 28≤v) :
    4*Real.log (v:ℝ)-Real.log 250047 ≤ projectiveHeight v ∧
    projectiveHeight v ≤ 4*Real.log (v:ℝ) := by
  have vp : 0<v := by linarith
  have v24 : 1≤v-24 := by linarith
  have hcube : 1≤(v-24)^3 := by
    simpa using pow_le_pow_left₀ (by norm_num : (0:ℤ)≤1) v24 3
  have np : 0<numerator v := by unfold numerator; positivity
  have dp : 0<denominator v := by unfold denominator; linarith
  have dn : denominator v≤numerator v := by
    unfold numerator denominator
    nlinarith
  have gpos := Int.gcd_pos_of_ne_zero_left (denominator v) (ne_of_gt np)
  have gle : Int.gcd (numerator v) (denominator v)≤729 :=
    Nat.le_of_dvd (by norm_num) (gcd_dvd_729 v)
  have nr : 0≤(numerator v:ℝ) := by exact_mod_cast le_of_lt np
  have dr : 0≤(denominator v:ℝ) := by exact_mod_cast le_of_lt dp
  have dnr : (denominator v:ℝ)≤(numerator v:ℝ) := by exact_mod_cast dn
  unfold projectiveHeight
  rw [abs_of_nonneg nr, abs_of_nonneg dr, max_eq_left dnr]
  have h := log_height_bounds (v := (v:ℝ))
    (g := (Int.gcd (numerator v) (denominator v):ℝ))
    (by exact_mod_cast hv) (by exact_mod_cast gpos) (by exact_mod_cast gle)
  simpa [numerator] using h

/-- The real logarithm grows with coefficient three, whereas the primitive
projective-pair height above grows with coefficient four. -/
theorem real_j_log_bounds {v : ℝ} (hv : 28≤v) :
    3*Real.log v-Real.log 343 ≤ Real.log (v*(v-24)^3/(v-27)) ∧
    Real.log (v*(v-24)^3/(v-27)) ≤ 3*Real.log v+Real.log 28 := by
  have vp : 0<v := by linarith
  have dp : 0<v-27 := by linarith
  have v24 : 0<v-24 := by linarith
  obtain ⟨hlo,hhi⟩ := numerator_bounds hv
  have low : v^3/343 ≤ v*(v-24)^3/(v-27) := by
    apply (le_div_iff₀ dp).mpr
    calc v^3/343*(v-27) ≤ v^3/343*v :=
           mul_le_mul_of_nonneg_left (by linarith) (by positivity)
         _ = v^4/343 := by ring
         _ ≤ v*(v-24)^3 := hlo
  have high : v*(v-24)^3/(v-27) ≤ 28*v^3 := by
    apply (div_le_iff₀ dp).mpr
    have hden : v/28≤v-27 := by linarith
    have hm := mul_le_mul_of_nonneg_left hden (by positivity : 0≤28*v^3)
    nlinarith
  have hl := Real.log_le_log (by positivity : 0<v^3/343) low
  have hh := Real.log_le_log (by positivity : 0<v*(v-24)^3/(v-27)) high
  rw [Real.log_div (pow_ne_zero 3 (ne_of_gt vp)) (by norm_num), Real.log_pow] at hl
  rw [Real.log_mul (by norm_num : (28:ℝ)≠0) (pow_ne_zero 3 (ne_of_gt vp)), Real.log_pow] at hh
  norm_num at hl hh
  constructor <;> linarith

end ArithCoh.Parshin.IterationEleven
