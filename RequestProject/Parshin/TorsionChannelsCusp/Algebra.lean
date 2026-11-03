import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

set_option autoImplicit false
namespace ArithCoh.Parshin.TorsionChannelsCusp

/-- Weighted cost of a finite collection of ramification indices. -/
def cost {ι : Type*} (s : Finset ι) (e : ι → ℕ) : ℚ :=
  ∑ i ∈ s, (1 - (Nat.gcd 6 (e i) : ℚ) / 6)

theorem local_cost_bound (e : ℕ) (he : 0 < e) :
    (5 : ℚ) * e / 6 - (e - 1 : ℚ) ≤ 1 - (Nat.gcd 6 e : ℚ) / 6 := by
  have h : Nat.gcd 6 e ≤ e := Nat.gcd_le_right 6 he
  have hq : (Nat.gcd 6 e : ℚ) ≤ e := by exact_mod_cast h
  linarith

/-- The algebraic consequence of a ramification budget; the budget itself
must be obtained from the actual rational map, not assumed as geometry. -/
theorem budget_bound {ι : Type*} (s : Finset ι) (e : ι → ℕ) (d B : ℚ)
    (he : ∀ i ∈ s, 0 < e i)
    (hdegree : ∑ i ∈ s, (e i : ℚ) = 4*d)
    (hbudget : ∑ i ∈ s, ((e i : ℚ)-1) ≤ B) :
    (10 : ℚ)/3*d-B ≤ cost s e := by
  have h := Finset.sum_le_sum (fun i hi => local_cost_bound (e i) (he i hi))
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
    hdegree] at h
  simp only [Finset.sum_sub_distrib, hdegree] at hbudget
  unfold cost
  rw [Finset.sum_sub_distrib, ← Finset.sum_div]
  linarith

theorem rational_cost {ι : Type*} (s : Finset ι) (e : ι → ℕ) (d : ℚ)
    (he : ∀ i ∈ s, 0 < e i)
    (hd : ∑ i ∈ s, (e i : ℚ) = 4*d)
    (hr : ∑ i ∈ s, ((e i : ℚ)-1) ≤ 2*d-2) :
    (4 : ℚ)/3*d+2 ≤ cost s e := by
  have h := budget_bound s e d (2*d-2) he hd hr
  linarith

theorem polynomial_cost {ι : Type*} (s : Finset ι) (e : ι → ℕ) (d : ℚ)
    (he : ∀ i ∈ s, 0 < e i)
    (hd : ∑ i ∈ s, (e i : ℚ) = 4*d)
    (hr : ∑ i ∈ s, ((e i : ℚ)-1) ≤ d-1) :
    (7 : ℚ)/3*d+1 ≤ cost s e := by
  have h := budget_bound s e d (d-1) he hd hr
  linarith

theorem rational_ratio (d S : ℚ) (hd : 0 < d) (h : 4/3*d+2 ≤ S) :
    1/3+1/(2*d) ≤ S/(4*d) := by
  apply (le_div_iff₀ (by positivity : (0:ℚ)<4*d)).mpr
  field_simp
  nlinarith

theorem polynomial_ratio (d S : ℚ) (hd : 0 < d) (h : 7/3*d+1 ≤ S) :
    7/12+1/(4*d) ≤ S/(4*d) := by
  apply (le_div_iff₀ (by positivity : (0:ℚ)<4*d)).mpr
  field_simp
  nlinarith

theorem rational_threshold (d : ℚ) (hd : 0 < d) :
    (1:ℚ)/9 < 1/3+1/(2*d) := by
  have : (0:ℚ)<1/(2*d) := by positivity
  linarith

theorem polynomial_threshold (d : ℚ) (hd : 0 < d) :
    (1:ℚ)/9 < 7/12+1/(4*d) := by
  have : (0:ℚ)<1/(4*d) := by positivity
  linarith

/-- Universal identity, independent of any numerical regression. -/
theorem sharp_factorization {R : Type*} [CommRing R] (T : R) :
    432*(5*T-110592*T^5)^4-1 =
    (110592*T^4-1)^2 *
      (5283615080448*T^12-859963392*T^8+48816*T^4-1) := by ring

theorem sharp_weight :
    (4*(1-(Nat.gcd 6 2:ℚ)/6)+12*(1-(Nat.gcd 6 1:ℚ)/6))/20 =
      (19:ℚ)/30 := by norm_num

theorem sharp_equality : (19:ℚ)/30 = 7/12+1/(4*5) := by norm_num

theorem channel_census : Nat.choose 5 2 = 10 ∧ 5*3 = 15 ∧
    Nat.choose 3 2 = 3 ∧ 10+15+3 = 28 := by decide

theorem integral_coefficients :
    (1/12:ℚ)*2*(1/288) = 1/1728 ∧
    (-1/24:ℚ)/(1/1728) = -72 ∧
    (1/12:ℚ)*(-1/3) = -1/36 := by norm_num

/-- Projection of the raw second-order vector is the Wronskian wedge. -/
theorem second_order_wedge {R : Type*} [CommRing R]
    (s a b da db : R) : a*(s^2*db)-b*(s^2*da) = s^2*(a*db-b*da) := by ring

/-- Truncated elliptic relation after the specified coordinate substitution.
No relative Jacobian incidence equation is identified here. -/
theorem elliptic_expansion {R : Type*} [CommRing R] (v : R) :
    let t := v^2-3*v^4
    (1+v^2-v^4)*(1-2*t)-(1-t) = 8*v^6-6*v^8 := by ring

/-- Numerators and denominators of the five displayed local scalars are
prime to five; this is an integer certificate, not a change of Hodge frame. -/
theorem five_unit_certificates :
    Nat.Coprime 5 1728 ∧ Nat.Coprime 5 24 ∧ Nat.Coprime 5 36 ∧
    Nat.Coprime 5 72 := by norm_num [Nat.Coprime]

/-- Formal inversion through order four in the genus-two local parameter. -/
theorem genus_two_inverse {R : Type*} [CommRing R] (x : R) :
    x*(x-1)*(x-2)*(x-3)*(x-4) =
      24*x-50*x^2+35*x^3-10*x^4+x^5 := by ring

theorem inverse_coefficients :
    24*(1/24:ℚ)=1 ∧ 24*(25/6912:ℚ)-50*(1/24:ℚ)^2=0 ∧
    4*(25/6912:ℚ)=25/1728 := by norm_num

/-- Complete sixth powers cannot consume more than six fifths of the
ramification budget at any positive multiplicity. -/
theorem sixth_power_local (e : ℕ) (he : 0 < e) :
    5*(6*(e/6)) ≤ 6*(e-1) := by omega

theorem sixth_power_degree {ι : Type*} (s : Finset ι) (e : ι → ℕ)
    (d a : ℚ) (he : ∀ i ∈ s, 0 < e i)
    (hr : ∑ i ∈ s, ((e i : ℚ)-1) ≤ d-1)
    (ha : a = 4*d-∑ i ∈ s, (6*(e i/6) : ℕ)) :
    (14*d+6)/5 ≤ a := by
  have hlocal : ∀ i ∈ s, (5:ℚ)*(6*(e i/6):ℕ) ≤ 6*((e i:ℚ)-1) := by
    intro i hi
    have h := sixth_power_local (e i) (he i hi)
    have hp := he i hi
    have hn : e i-1+1=e i := by omega
    have hc : ((e i-1:ℕ):ℚ) = (e i:ℚ)-1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ e i), Nat.cast_one]
    have hq : (5:ℚ)*(6*(e i/6):ℕ) ≤ 6*((e i-1:ℕ):ℚ) := by exact_mod_cast h
    rwa [hc] at hq
  have hs := Finset.sum_le_sum (fun i hi => hlocal i hi)
  simp only [← Finset.mul_sum] at hs
  simp only [Nat.cast_sum] at ha
  linarith

end ArithCoh.Parshin.TorsionChannelsCusp

-- Focused recursive axiom reports for the declarations compiled above.
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.local_cost_bound
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.budget_bound
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.rational_cost
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.polynomial_cost
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.rational_ratio
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.polynomial_ratio
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.rational_threshold
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.polynomial_threshold
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.sharp_factorization
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.sharp_weight
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.sharp_equality
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.channel_census
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.integral_coefficients
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.second_order_wedge
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.elliptic_expansion
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.five_unit_certificates
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.genus_two_inverse
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.inverse_coefficients

#print axioms ArithCoh.Parshin.TorsionChannelsCusp.sixth_power_local
#print axioms ArithCoh.Parshin.TorsionChannelsCusp.sixth_power_degree
