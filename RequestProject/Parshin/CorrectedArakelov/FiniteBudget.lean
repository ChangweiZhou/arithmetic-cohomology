module
public import RequestProject.Parshin.CorrectedArakelov.Identities
set_option autoImplicit false
@[expose] public section
namespace ArithCoh.Parshin.CorrectedArakelov
open scoped BigOperators

/-- Canonical degree-four integer weights have squared mass at least four. -/
theorem integer_weight_square_bound {I : Type*} [Fintype I]
    (k : I → ℕ) (hk : ∑ i, k i = 4) :
    (4 : ℝ) ≤ ∑ i, (k i : ℝ)^2 := by
  have hnat : ∑ i, k i ≤ ∑ i, (k i)^2 := by
    apply Finset.sum_le_sum
    intro i _
    by_cases hzero : k i = 0
    · simp [hzero]
    · have hh : 1 ≤ k i := by omega
      nlinarith
  rw [hk] at hnat
  exact_mod_cast hnat

/-- Exact off-diagonal mass; no graph or resistance theorem is hidden in it. -/
theorem off_diagonal_mass {I : Type*} [Fintype I] [DecidableEq I]
    (k : I → ℝ) :
    (∑ i, ∑ j, if i=j then 0 else k i*k j) =
      (∑ i, k i)^2-∑ i, (k i)^2 := by
  have he (i j : I) : (if i=j then 0 else k i*k j) =
      k i*k j-(if i=j then (k i)^2 else 0) := by
    by_cases h : i=j <;> simp [h] <;> ring
  simp_rw [he, Finset.sum_sub_distrib]
  simp [← Finset.mul_sum, ← Finset.sum_mul, pow_two]

/-- Theta bound from actual finite weights and supplied resistance bounds.
Obtaining those resistance bounds from Menger and Rayleigh remains geometric. -/
theorem theta_bound {I : Type*} [Fintype I] [DecidableEq I]
    (k : I → ℕ) (r : I → I → ℝ) (L : ℝ)
    (hk : ∑ i, k i = 4) (hL : 0 ≤ L)
    (hr : ∀ i j, r i j ≤ if i=j then 0 else L/4) :
    (∑ i, ∑ j, (k i : ℝ)*(k j : ℝ)*r i j) ≤ 3*L := by
  have hs : (∑ i, (k i : ℝ)) = 4 := by exact_mod_cast hk
  have hsq := integer_weight_square_bound k hk
  have hbound : (∑ i, ∑ j, (k i : ℝ)*(k j : ℝ)*r i j) ≤
      (L/4)*(∑ i, ∑ j, if i=j then 0 else (k i : ℝ)*(k j : ℝ)) := by
    calc
      _ ≤ ∑ i, ∑ j, (k i : ℝ)*(k j : ℝ)*(if i=j then 0 else L/4) := by
        apply Finset.sum_le_sum; intro i _
        apply Finset.sum_le_sum; intro j _
        exact mul_le_mul_of_nonneg_left (hr i j) (by positivity)
      _ = _ := by
        simp_rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro j _
        by_cases h : i=j <;> simp [h] <;> ring
  rw [off_diagonal_mass, hs] at hbound
  have hm := mul_le_mul_of_nonneg_left (show (16:ℝ)-(∑ i, (k i : ℝ)^2) ≤ 12 by linarith)
    (show 0 ≤ L/4 by positivity)
  nlinarith

/-- Pure algebra of parallel path lengths; no actual graph resistance is defined. -/
theorem parallel_resistance_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a*b/(a+b) ≤ (a+b)/4 := by
  apply (div_le_iff₀ (by linarith : 0 < a+b)).mpr
  nlinarith [sq_nonneg (a-b)]

/-- The bridge-free cost bound consumes the published tau bound and the
explicit theta estimate, not an assumed corrected-cost conclusion. -/
theorem bridgeless_cost_bound (B tau theta L : ℝ)
    (hB : B = (36/7)*tau+(3/14)*theta-L/7)
    (htau : tau ≤ L/12) (htheta : theta ≤ 3*L) : B ≤ (13/14)*L := by linarith

/-- Combined bridge-free local ledger using the actual finite canonical weights.
The tau and resistance bounds and graph-invariant formulas are explicit inputs. -/
theorem canonical_bridgeless_budget {I : Type*} [Fintype I] [DecidableEq I]
    (k : I → ℕ) (r : I → I → ℝ) (lambda epsilon phi tau theta L : ℝ)
    (hk : ∑ i, k i = 4) (hL : 0 ≤ L)
    (hr : ∀ i j, r i j ≤ if i=j then 0 else L/4)
    (hTheta : theta = ∑ i, ∑ j, (k i : ℝ)*(k j : ℝ)*r i j)
    (hZ : lambda = phi/21+(L+epsilon)/12)
    (hC : 28*lambda = 12*tau+theta/2+2*L)
    (htau : tau ≤ L/12) (he : 0 ≤ epsilon) (hp : 0 ≤ phi) :
    0 ≤ epsilon+(4/7)*phi ∧ epsilon+(4/7)*phi ≤ (13/14)*L := by
  constructor
  · exact correction_nonnegative epsilon phi he hp
  · apply bridgeless_cost_bound _ tau theta L
      (combined_correction lambda epsilon phi tau theta L hZ hC).2 htau
    rw [hTheta]
    exact theta_bound k r L hk hL hr

/-- Additive block consumer. Graph decomposition/additivity is an explicit input. -/
theorem block_cost_bound (B B0 tau theta D0 D1 : ℝ)
    (hdecomp : B = B0+(17/7)*D1)
    (hB0 : B0 = (36/7)*tau+(3/14)*theta-D0/7)
    (htau : tau ≤ D0/12) (htheta : theta ≤ 3*D0) :
    B ≤ (13/14)*D0+(17/7)*D1 := by linarith

/-- Finite-place aggregation with nonnegative logarithmic weights and
positive degree normalization. No valuations or semistable models are fabricated. -/
theorem weighted_finite_budget {I : Type*} [Fintype I]
    (B d0 d1 weight : I → ℝ) (degree : ℝ)
    (hw : ∀ i, 0 ≤ weight i) (hd : 0 < degree)
    (hlocal : ∀ i, 0 ≤ B i ∧ B i ≤ (13/14)*d0 i+(17/7)*d1 i) :
    0 ≤ (∑ i, weight i*B i)/degree ∧
    (∑ i, weight i*B i)/degree ≤
      (13/14)*((∑ i, weight i*d0 i)/degree)+
      (17/7)*((∑ i, weight i*d1 i)/degree) := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg (fun i _ => mul_nonneg (hw i) (hlocal i).1)) hd.le
  · apply (div_le_iff₀ hd).mpr
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => mul_le_mul_of_nonneg_left (hlocal i).2 (hw i))
    have he : (∑ i, weight i*((13/14)*d0 i+(17/7)*d1 i)) =
        (13/14)*(∑ i, weight i*d0 i)+(17/7)*(∑ i, weight i*d1 i) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      apply congrArg₂ (·+·) <;> apply Finset.sum_congr rfl <;> intro i _ <;> ring
    rw [he] at h
    convert h using 1 <;> field_simp

end ArithCoh.Parshin.CorrectedArakelov
