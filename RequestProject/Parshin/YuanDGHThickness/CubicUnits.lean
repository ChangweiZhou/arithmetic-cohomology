module
public import Mathlib.Tactic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.YuanDGHThickness

def cubic {R : Type*} [CommRing R] (n t : R) : R :=
  t^3-n*t^2+(n-1)*t+1

def rootInverse {R : Type*} [CommRing R] (n t : R) : R :=
  -t^2+n*t-(n-1)

def complementInverse {R : Type*} [CommRing R] (n t : R) : R :=
  (1-t)^2+(n-3)*(1-t)+(2-n)

/-- Explicit unit certificates in every commutative root algebra. -/
theorem cubic_unit_certificates {R : Type*} [CommRing R] (n t : R)
    (hf : cubic n t = 0) :
    t*rootInverse n t = 1 ∧ (1-t)*complementInverse n t = 1 := by
  have ha : t*rootInverse n t = 1-cubic n t := by
    unfold rootInverse cubic; ring
  have hb : (1-t)*complementInverse n t = 1-cubic n t := by
    unfold complementInverse cubic; ring
  simpa only [hf, sub_zero] using And.intro ha hb

theorem cubic_roots_are_units {R : Type*} [CommRing R] (n t : R)
    (hf : cubic n t = 0) : IsUnit t ∧ IsUnit (1-t) := by
  obtain ⟨ha, hb⟩ := cubic_unit_certificates n t hf
  constructor
  · exact isUnit_iff_exists.mpr ⟨rootInverse n t, ha, by rw [mul_comm]; exact ha⟩
  · exact isUnit_iff_exists.mpr ⟨complementInverse n t, hb, by rw [mul_comm]; exact hb⟩

def J {F : Type*} [Field F] (t : F) : F := 64*(1+3*t)^3/(t*(1-t)^2)
def Jstar {F : Type*} [Field F] (t : F) : F := 64*(4-3*t)^3/((1-t)*t^2)

/-- The two quotient expressions are polynomials in the integral root, rather
than expressions introducing finite denominators. -/
theorem quotient_polynomial_forms {F : Type*} [Field F] (n t : F)
    (hf : cubic n t = 0) :
    J t = 64*(1+3*t)^3*rootInverse n t*(complementInverse n t)^2 ∧
    Jstar t = 64*(4-3*t)^3*complementInverse n t*(rootInverse n t)^2 := by
  obtain ⟨ha, hb⟩ := cubic_unit_certificates n t hf
  have ht : t ≠ 0 := by intro h; simp [h] at ha
  have hc : 1-t ≠ 0 := by intro h; rw [h, zero_mul] at hb; exact zero_ne_one hb
  have hi : t⁻¹ = rootInverse n t := inv_eq_of_mul_eq_one_right ha
  have hj : (1-t)⁻¹ = complementInverse n t := inv_eq_of_mul_eq_one_right hb
  constructor <;> simp only [J, Jstar, div_eq_mul_inv, mul_inv_rev, ← inv_pow, hi, hj] <;> ring


theorem cubic_endpoints (n : ℝ) :
    cubic n 1 = 1 ∧ cubic n (-1) = 1-2*n := by
  unfold cubic
  constructor <;> ring

theorem cubic_endpoint_formula (n : ℝ) (hn : n ≠ 2) :
    cubic n (1+2/(n-2)) = -(n^3-2*n^2-8*n+8)/(n-2)^3 := by
  unfold cubic
  have hd : n-2 ≠ 0 := sub_ne_zero.mpr hn
  field_simp
  ring

theorem shifted_endpoint_numerator (m : ℝ) :
    (m+4)^3-2*(m+4)^2-8*(m+4)+8 = m^3+10*m^2+24*m+8 := by ring

/-- Actual real root existence, proved with the intermediate value theorem. -/
theorem exists_near_one_root (n : ℝ) (hn : 4 ≤ n) :
    ∃ r : ℝ, 1 < r ∧ r < 1+2/(n-2) ∧ cubic n r = 0 := by
  have hd : 0 < n-2 := by linarith
  have hpos : 0 < n^3-2*n^2-8*n+8 := by
    have hm : 0 ≤ n-4 := by linarith
    have he := shifted_endpoint_numerator (n-4)
    have hp : 0 ≤ (n-4)^3 := pow_nonneg hm 3
    nlinarith [sq_nonneg (n-4)]
  have he : cubic n (1+2/(n-2)) < 0 := by
    rw [cubic_endpoint_formula n (by linarith)]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hpos) (pow_pos hd 3)
  have hab : (1:ℝ) ≤ 1+2/(n-2) := by
    have : 0 < 2/(n-2) := div_pos (by norm_num) hd
    linarith
  have hf : ContinuousOn (cubic n) (Set.Icc 1 (1+2/(n-2))) := by
    unfold cubic
    fun_prop
  have hz : (0:ℝ) ∈ Set.Ioo (cubic n (1+2/(n-2))) (cubic n 1) :=
    ⟨he, by rw [(cubic_endpoints n).1]; norm_num⟩
  obtain ⟨r, hr, hf⟩ := intermediate_value_Ioo' hab hf hz
  exact ⟨r, hr.1, hr.2, hf⟩

theorem near_one_bounds (n r : ℝ) (hn : 4 ≤ n)
    (hr : 1 < r) (hu : r < 1+2/(n-2)) :
    r < 2 ∧ 0 < (r-1)*(n-2) ∧ (r-1)*(n-2) < 2 := by
  have hd : 0 < n-2 := by linarith
  have ht : r-1 < 2/(n-2) := by linarith
  have hmul := (lt_div_iff₀ hd).mp ht
  have hf : 2/(n-2) ≤ 1 := (div_le_iff₀ hd).mpr (by linarith)
  exact ⟨by linarith, mul_pos (by linarith) hd, hmul⟩

theorem J_lower_bound (n r : ℝ) (hn : 4 ≤ n)
    (hr : 1 < r) (hu : r < 1+2/(n-2)) :
    512*(n-2)^2 ≤ |J r| := by
  obtain ⟨hr2, ht0, ht2⟩ := near_one_bounds n r hn hr hu
  have hden : 0 < r*(1-r)^2 := mul_pos (by linarith) (sq_pos_of_ne_zero (by linarith))
  have hsq : ((r-1)*(n-2))^2 ≤ 4 := by nlinarith
  have hb : (r*(1-r)^2)*(n-2)^2 ≤ 8 := calc
    _ = r*((r-1)*(n-2))^2 := by ring
    _ ≤ 2*4 := mul_le_mul (le_of_lt hr2) hsq (sq_nonneg _) (by norm_num)
    _ = 8 := by norm_num
  have hnum : 4096 ≤ 64*(1+3*r)^3 := by
    have hpow : (4:ℝ)^3 ≤ (1+3*r)^3 := by gcongr; linarith
    norm_num at hpow
    linarith
  have hJ : 512*(n-2)^2 ≤ J r := by
    unfold J
    apply (le_div_iff₀ hden).mpr
    nlinarith
  exact le_trans hJ (le_abs_self _)

theorem Jstar_lower_bound (n r : ℝ) (hn : 14 ≤ n)
    (hr : 1 < r) (hu : r < 1+2/(n-2)) :
    n-2 ≤ |Jstar r| := by
  obtain ⟨hr2, ht0, ht2⟩ := near_one_bounds n r (by linarith) hr hu
  have hd : 0 < n-2 := by linarith
  have hgap : 1/2 < 4-3*r := by
    have hsmall : 2/(n-2) ≤ 1/6 := (div_le_iff₀ hd).mpr (by linarith)
    linarith
  have hden : 0 < (r-1)*r^2 := mul_pos (by linarith) (sq_pos_of_ne_zero (by linarith))
  have hs : r^2 ≤ 4 := by nlinarith
  have hb : ((r-1)*r^2)*(n-2) ≤ 8 := calc
    _ = ((r-1)*(n-2))*r^2 := by ring
    _ ≤ 2*4 := mul_le_mul (le_of_lt ht2) hs (sq_nonneg _) (by norm_num)
    _ = 8 := by norm_num
  have hnum : 8 ≤ 64*(4-3*r)^3 := by
    have hpow : (1/2:ℝ)^3 ≤ (4-3*r)^3 := by gcongr
    norm_num at hpow
    linarith
  have he : -Jstar r = 64*(4-3*r)^3/((r-1)*r^2) := by
    unfold Jstar
    rw [show 1-r = -(r-1) by ring, neg_mul, div_neg]
    ring
  have hh : n-2 ≤ -Jstar r := by
    rw [he]
    apply (le_div_iff₀ hden).mpr
    linarith
  exact le_trans hh (neg_le_abs _)

/-- Both diagrams simultaneously escape every archimedean size bound. No
fixed number field, Weil-height construction or irreducibility is asserted here. -/
theorem simultaneous_unbounded_quotients (B : ℝ) :
    ∃ n r : ℝ, 14 ≤ n ∧ cubic n r = 0 ∧ B < |J r| ∧ B < |Jstar r| := by
  let n : ℝ := max 14 (B+3)
  have hn : 14 ≤ n := le_max_left _ _
  have hB : B+3 ≤ n := le_max_right _ _
  obtain ⟨r, hr, hu, hf⟩ := exists_near_one_root n (by linarith)
  have hJ := J_lower_bound n r (by linarith) hr hu
  have hS := Jstar_lower_bound n r hn hr hu
  exact ⟨n, r, hn, hf, by nlinarith [sq_nonneg (n-3)], by linarith⟩

end ArithCoh.Parshin.YuanDGHThickness
