module
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.OddCompensation

/-- The primitive integral discriminant, not a stable discriminant. -/
def Q (u v : ℕ) : ℤ := 4 * (u : ℤ)^4 - (v : ℤ)^4
def oddPart (n : ℤ) : ℕ := ordCompl[2] n.natAbs

theorem oddPart_eq (n : ℤ) (h : ¬ (2 : ℤ) ∣ n) : oddPart n = n.natAbs := by
  unfold oddPart
  apply (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ (by norm_num)).mpr
  right
  simpa only [← Int.natCast_dvd] using h

theorem oddPart_four_mul (n : ℤ) : oddPart (4*n) = oddPart n := by
  unfold oddPart
  rw [Int.natAbs_mul]
  change ordCompl[2] (2^2 * n.natAbs) = _
  exact Nat.ordCompl_self_pow_mul _ _ (by norm_num)

theorem oddPart_neg (n : ℤ) : oddPart (-n) = oddPart n := by
  simp [oddPart]

theorem odd_integer_nonzero {n : ℤ} (h : ¬ (2 : ℤ) ∣ n) : n ≠ 0 := by
  intro hn; apply h; simp [hn]

theorem odd_v_factors (u v : ℕ) (hv : v % 2 = 1) :
    ¬ (2 : ℤ) ∣ (2*(u : ℤ)^2-(v : ℤ)^2) ∧
    ¬ (2 : ℤ) ∣ (2*(u : ℤ)^2+(v : ℤ)^2) := by
  have hv' : (v : ℤ) % 2 = 1 := by exact_mod_cast hv
  constructor <;> rw [Int.dvd_iff_emod_eq_zero] <;>
    simp [Int.sub_emod, Int.add_emod, Int.mul_emod, pow_two, hv']

theorem odd_u_factors (u w : ℕ) (hu : u % 2 = 1) :
    ¬ (2 : ℤ) ∣ ((u : ℤ)^2-2*(w : ℤ)^2) ∧
    ¬ (2 : ℤ) ∣ ((u : ℤ)^2+2*(w : ℤ)^2) := by
  have hu' : (u : ℤ) % 2 = 1 := by exact_mod_cast hu
  constructor <;> rw [Int.dvd_iff_emod_eq_zero] <;>
    simp [Int.sub_emod, Int.add_emod, Int.mul_emod, pow_two, hu']

theorem odd_v_formula (u v : ℕ) (hv : v % 2 = 1) :
    oddPart (Q u v) = (2*(u : ℤ)^2-(v : ℤ)^2).natAbs * (2*u^2+v^2) := by
  have hf : Q u v = (2*(u : ℤ)^2-(v : ℤ)^2)*(2*(u : ℤ)^2+(v : ℤ)^2) := by
    unfold Q; ring
  rw [hf, oddPart, Int.natAbs_mul, Nat.ordCompl_mul]
  have h := odd_v_factors u v hv
  rw [← oddPart, ← oddPart, oddPart_eq _ h.1, oddPart_eq _ h.2]
  congr 1

theorem even_v_formula (u w : ℕ) (hu : u % 2 = 1) :
    oddPart (Q u (2*w)) = ((u : ℤ)^2-2*(w : ℤ)^2).natAbs * (u^2+2*w^2) := by
  have hf : Q u (2*w) = 4*((u : ℤ)^2-2*(w : ℤ)^2)*((u : ℤ)^2+2*(w : ℤ)^2) := by
    unfold Q; push_cast; ring
  rw [hf, mul_assoc, oddPart_four_mul, oddPart, Int.natAbs_mul, Nat.ordCompl_mul]
  have h := odd_u_factors u w hu
  rw [← oddPart, ← oddPart, oddPart_eq _ h.1, oddPart_eq _ h.2]
  congr 1

theorem coprime_even_odd (u v : ℕ) (h : u.Coprime v) (hv : v % 2 = 0) : u % 2 = 1 := by
  have hu : ¬ 2 ∣ u := by
    intro hu
    have htwo := Nat.dvd_gcd hu (Nat.dvd_of_mod_eq_zero hv)
    rw [h.gcd_eq_one] at htwo
    norm_num at htwo
  have := Nat.mod_lt u (by norm_num : 0 < 2)
  rw [Nat.dvd_iff_mod_eq_zero] at hu
  omega

/-- No local geometric input is needed for the global odd-part bound. -/
theorem odd_compensation (u v : ℕ) (hcop : u.Coprime v) :
    u^2 ≤ oddPart (Q u v) ∧ (max (2*u) v)^2 ≤ 4*oddPart (Q u v) := by
  have hvlt := Nat.mod_lt v (by norm_num : 0 < 2)
  by_cases hv : v % 2 = 1
  · rw [odd_v_formula u v hv]
    have hpos : 1 ≤ (2*(u : ℤ)^2-(v : ℤ)^2).natAbs := by
      have := Int.natAbs_pos.mpr (odd_integer_nonzero (odd_v_factors u v hv).1)
      omega
    have hmul : 2*u^2+v^2 ≤ (2*(u : ℤ)^2-(v : ℤ)^2).natAbs*(2*u^2+v^2) := by
      nlinarith
    constructor
    · nlinarith
    · rcases le_total (2*u) v with hh | hh
      · rw [max_eq_right hh]; nlinarith
      · rw [max_eq_left hh]; nlinarith
  · have hv0 : v % 2 = 0 := by omega
    have hu := coprime_even_odd u v hcop hv0
    obtain ⟨w, hw⟩ := Nat.dvd_of_mod_eq_zero hv0
    subst v
    rw [even_v_formula u w hu]
    have hpos : 1 ≤ ((u : ℤ)^2-2*(w : ℤ)^2).natAbs := by
      have := Int.natAbs_pos.mpr (odd_integer_nonzero (odd_u_factors u w hu).1)
      omega
    have hmul : u^2+2*w^2 ≤ ((u : ℤ)^2-2*(w : ℤ)^2).natAbs*(u^2+2*w^2) := by
      nlinarith
    constructor
    · nlinarith
    · rcases le_total (2*u) (2*w) with hh | hh
      · rw [max_eq_right hh]; nlinarith
      · rw [max_eq_left hh]; nlinarith

theorem Q_ne_zero (u v : ℕ) (hu : u ≠ 0) (hcop : u.Coprime v) : Q u v ≠ 0 := by
  intro hq
  have h := (odd_compensation u v hcop).1
  simp [hq, oddPart] at h
  omega

def oddNat (u : ℕ) : ℕ := ordCompl[2] u
noncomputable def Hodd (u : ℕ) : ℝ := Real.log (oddNat u : ℝ)
noncomputable def Dodd (u v : ℕ) : ℝ := 2*Real.log (oddPart (Q u v) : ℝ)

/-- A proved arithmetic budget; identification with stable-place totals is separate. -/
theorem finite_budget (u v : ℕ) (hu : 0 < u) (hcop : u.Coprime v) :
    Hodd u ≤ Dodd u v / 4 ∧ Hodd u - 2*Dodd u v ≤ -(7/4)*Dodd u v := by
  have huR : 0 < (u : ℝ) := by exact_mod_cast hu
  have ho : 0 < oddNat u := Nat.ordCompl_pos 2 (by omega)
  have hle : (oddNat u : ℝ) ≤ u := by exact_mod_cast Nat.ordCompl_le u 2
  have hlog := Real.log_le_log (by exact_mod_cast ho) hle
  have hb : (u : ℝ)^2 ≤ (oddPart (Q u v) : ℝ) := by
    exact_mod_cast (odd_compensation u v hcop).1
  have hs := Real.log_le_log (sq_pos_of_pos huR) hb
  rw [Real.log_pow] at hs
  norm_num at hs
  unfold Hodd Dodd
  constructor <;> linarith

theorem height_budget (u v : ℕ) (hu : 0 < u) (hcop : u.Coprime v) :
    4*Real.log (max (2*u) v : ℝ)-4*Real.log 2 ≤ Dodd u v := by
  have hm : 0 < (max (2*u) v : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (by omega : 0 < 2*u) (le_max_left _ _)
  have hq : 0 < (oddPart (Q u v) : ℝ) := by
    have hh := (odd_compensation u v hcop).1
    exact_mod_cast (by nlinarith : 0 < oddPart (Q u v))
  have hb : (max (2*u) v : ℝ)^2 ≤ 4*(oddPart (Q u v) : ℝ) := by
    exact_mod_cast (odd_compensation u v hcop).2
  have hh := Real.log_le_log (sq_pos_of_pos hm) hb
  rw [Real.log_pow, Real.log_mul (by norm_num : (4:ℝ) ≠ 0) hq.ne'] at hh
  have h4 : Real.log (4:ℝ) = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    norm_num
  unfold Dodd
  rw [h4] at hh
  norm_num at hh
  linarith
theorem odd_part_squared_bound (u v : ℕ) (hc : u.Coprime v) :
    (oddNat u)^2 ≤ oddPart (Q u v) := by
  have hl : oddNat u ≤ u := Nat.ordCompl_le u 2
  have hb := (odd_compensation u v hc).1
  nlinarith

/-- Signed inputs reduce to absolute values because every exponent is even. -/
theorem Q_absolute_inputs (u v : ℤ) : Q u.natAbs v.natAbs = 4*u^4-v^4 := by
  unfold Q
  simp only [Int.natCast_natAbs, show |u|^4 = u^4 by nlinarith [sq_abs u],
    show |v|^4 = v^4 by nlinarith [sq_abs v]]

theorem signed_odd_compensation (u v : ℤ) (hc : u.natAbs.Coprime v.natAbs) :
    u.natAbs^2 ≤ oddPart (4*u^4-v^4) ∧
    (max (2*u.natAbs) v.natAbs)^2 ≤ 4*oddPart (4*u^4-v^4) := by
  rw [← Q_absolute_inputs]
  exact odd_compensation _ _ hc

end ArithCoh.Parshin.OddCompensation
