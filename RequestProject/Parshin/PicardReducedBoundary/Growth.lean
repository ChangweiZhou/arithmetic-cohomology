import RequestProject.Parshin.PicardReducedBoundary.Tower
import RequestProject.Parshin.PicardReducedBoundary.Budgets
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardReducedBoundary

/-- Sum of normalized local gap bounds. Actual stable-node data must produce
these local inputs; this is not a construction of a stable field. -/
theorem aggregate_gap {ι : Type*} (S : Finset ι) (k : ι→ℕ)
    (L D R : ι→ℝ) (hD : ∀ p ∈ S, D p=(k p:ℝ)/6*L p)
    (hR : ∀ p ∈ S, R p≤(Nat.gcd 6 (k p):ℝ)/6*L p) :
    (∑ p ∈ S, ((k p:ℝ)-(Nat.gcd 6 (k p):ℝ))/6*L p)≤
      (∑ p ∈ S, D p)-(∑ p ∈ S, R p) := by
  rw [←Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro p hp
  rw [hD p hp]
  linarith [hR p hp]

/-- The tower size bound converts the prime-five thickness gap to log height. -/
theorem log_gap (n : ℕ) (t : ℤ) (ht : 0<t) (hsize : t<(5:ℤ)^(n+1))
    (D R : ℝ) (hD : D=(n:ℝ)/6*Real.log 5) (hR : R≤Real.log 5) :
    (1/2)*Real.log (t:ℝ)-(7/2)*Real.log 5≤3*(D-R) := by
  have hcast : (t:ℝ)<(5:ℝ)^(n+1) := by exact_mod_cast hsize
  have ht' : 0<(t:ℝ) := by exact_mod_cast ht
  have hl := Real.log_le_log ht' hcast.le
  rw [Real.log_pow] at hl
  push_cast at hl
  rw [hD]
  nlinarith

/-- Reduced-boundary diagnostic, with all three geometric/metric bridges
visible: thick bound, normalized thickness and contracted count. -/
theorem diagnostic_lower (n : ℕ) (t : ℤ) (ht : 0<t)
    (hsize : t<(5:ℤ)^(n+1)) (W D R delta B D5 R5 : ℝ)
    (hB : |W-3*(D+delta)|≤B)
    (hD5 : D5=(n:ℝ)/6*Real.log 5) (hR5 : R5≤Real.log 5)
    (hother : D5-R5≤D-R) :
    (1/2)*Real.log (t:ℝ)-(7/2)*Real.log 5-B≤W-3*(R+delta) := by
  apply reduced_growth W D R delta B _ hB
  have := log_gap n t ht hsize D5 R5 hD5 hR5
  linarith

/-- Arbitrarily large five-adic contact: this unconditional integer statement
is the unbounded input, not an assumed arithmetic defect estimate. -/
theorem arbitrarily_deep_contact (N : ℕ) :
    ∃ n : ℕ, N<n ∧ ∃ t : ℤ, (5:ℤ)^n≤t ∧ t<(5:ℤ)^(n+1) ∧ ¬3∣t ∧
      (5:ℤ)^n∣F t ∧ ¬(5:ℤ)^(n+1)∣F t := by
  exact ⟨N+1,by omega,exact_contact_tower (N+1) (by omega)⟩
/-- Conditional unboundedness, keeping the thickness-versus-contracted
comparison separate from the independent two-sided Arakelov bound. -/
theorem diagnostic_unbounded (W D R delta D5 R5 : ℕ→ℝ) (B : ℝ)
    (hB : ∀ n, |W n-3*(D n+delta n)|≤B)
    (hD5 : ∀ n, D5 n=(n:ℝ)/6*Real.log 5)
    (hR5 : ∀ n, R5 n≤Real.log 5)
    (hother : ∀ n, D5 n-R5 n≤D n-R n) :
    ∀ C : ℝ, ∃ n : ℕ, 0<n ∧ C<W n-3*(R n+delta n) := by
  intro C
  have hL : 0<Real.log 5 := Real.log_pos (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt (2*(C+B+3*Real.log 5)/Real.log 5)
  have hn' : 2*(C+B+3*Real.log 5)/Real.log 5<(n+1:ℕ) := by
    exact lt_trans hn (by norm_num)
  have hc := (div_lt_iff₀ hL).mp hn'
  have hg : ((n+1:ℕ):ℝ)/2*Real.log 5-3*Real.log 5≤
      3*(D (n+1)-R (n+1)) := by
    have := hother (n+1)
    rw [hD5] at this
    linarith [hR5 (n+1)]
  have hb := reduced_growth (W (n+1)) (D (n+1)) (R (n+1))
    (delta (n+1)) B _ (hB (n+1)) hg
  exact ⟨n+1,by omega,by nlinarith⟩

end ArithCoh.Parshin.PicardReducedBoundary
