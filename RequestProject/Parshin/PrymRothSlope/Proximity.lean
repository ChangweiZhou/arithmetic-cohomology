import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Tactic

/-!
# Finite-root reduction of a proximity estimate

This file proves the deterministic part of applying rootwise approximation
estimates to a section with a finite, reduced zero set. Distinct metric roots
have a fixed separation radius, so at most one distance factor can be small.
Consequently a rootwise exponent `κ` remains `κ` for the product; it is not
multiplied by the degree of the section.

There is no Roth axiom or Roth theorem here. Rootwise approximation bounds,
and comparison of an actual normalized section with the product of its
normalized root distances, are separate inputs. A projective application
must supply a chordal metric/root realization and its factorization. The
generic metric theorem also handles nonreal projective roots once their
individual lower bounds have been established.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Parshin.PrymRothSlope

/-- A finite collection of positive constants has a common positive lower
bound. Empty collections cause no exceptional case downstream. -/
theorem exists_positive_uniform_lower_bound {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 < c i) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ i ∈ s, c₀ ≤ c i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by norm_num, by simp⟩
  | @insert a s ha ih =>
      obtain ⟨c₀, hc₀, hle⟩ := ih (fun i hi => hc i (Finset.mem_insert_of_mem hi))
      refine ⟨min (c a) c₀, lt_min (hc a (Finset.mem_insert_self a s)) hc₀, ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with hia | his
      · subst i
        exact min_le_left _ _
      · exact (min_le_right _ _).trans (hle i his)

/-- The separation radius is obtained from distinctness of a fixed finite
root set, rather than assumed as a parameter-dependent estimate. -/
theorem exists_root_separation_radius {ι X : Type*} [MetricSpace X]
    (s : Finset ι) (root : ι → X)
    (hDistinct : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → root i ≠ root j) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * r ≤ dist (root i) (root j) := by
  classical
  let pairs := (s.product s).filter (fun p : ι × ι => p.1 ≠ p.2)
  have hpos : ∀ p ∈ pairs, 0 < dist (root p.1) (root p.2) := by
    intro p hp
    obtain ⟨hp, hne⟩ := Finset.mem_filter.mp hp
    obtain ⟨hi, hj⟩ := Finset.mem_product.mp hp
    exact dist_pos.mpr (hDistinct p.1 hi p.2 hj hne)
  obtain ⟨c₀, hc₀, hle⟩ :=
    exists_positive_uniform_lower_bound pairs
      (fun p => dist (root p.1) (root p.2)) hpos
  refine ⟨min 1 (c₀ / 2), lt_min zero_lt_one (by linarith), min_le_left _ _, ?_⟩
  intro i hi j hj hij
  have hp : (i, j) ∈ pairs :=
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hi, hj⟩, hij⟩
  have h := hle (i, j) hp
  have hr := min_le_right (1 : ℝ) (c₀ / 2)
  linarith

/-- Distances to two separated roots cannot both be below the separation
radius. This is the reason the eventual product has just one exponent. -/
theorem at_most_one_small_root_distance {ι X : Type*} [MetricSpace X]
    (s : Finset ι) (root : ι → X) (x : X) {r : ℝ}
    (hSeparated : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      2 * r ≤ dist (root i) (root j))
    {i j : ι} (hi : i ∈ s) (hj : j ∈ s)
    (hSmallI : dist x (root i) < r) (hSmallJ : dist x (root j) < r) : i = j := by
  by_contra hij
  have hsep := hSeparated i hi j hj hij
  have htri := dist_triangle (root i) x (root j)
  rw [dist_comm (root i) x] at htri
  linarith

/-- An explicit conservative product constant. The exponent of `r` is the
number of roots, while the approximation exponent is used only once. -/
def separatedProductConstant (c r : ℝ) (n : ℕ) : ℝ := min 1 c * r ^ n

theorem separatedProductConstant_pos {c r : ℝ} (hc : 0 < c) (hr : 0 < r)
    (n : ℕ) : 0 < separatedProductConstant c r n :=
  mul_pos (lt_min zero_lt_one hc) (pow_pos hr n)

/-- Rootwise lower bounds imply a product lower bound without losing a
factor equal to the number of roots in the exponent. -/
theorem separated_root_product_lower_bound {ι X : Type*} [MetricSpace X]
    (s : Finset ι) (root : ι → X) (x : X) {c r κ H : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hrOne : r ≤ 1)
    (hκ : 0 ≤ κ) (hH : 0 ≤ H)
    (hSeparated : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      2 * r ≤ dist (root i) (root j))
    (hApprox : ∀ i ∈ s, c * Real.exp (-(κ * H)) ≤ dist x (root i)) :
    separatedProductConstant c r s.card * Real.exp (-(κ * H)) ≤
      ∏ i ∈ s, dist x (root i) := by
  classical
  have hExpNonneg := (Real.exp_pos (-(κ * H))).le
  have hExpOne : Real.exp (-(κ * H)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (mul_nonneg hκ hH)
  have hMinNonneg : 0 ≤ min (1 : ℝ) c := (lt_min zero_lt_one hc).le
  have hMinExpOne : min (1 : ℝ) c * Real.exp (-(κ * H)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left hExpOne hMinNonneg).trans
      (by simpa using (min_le_left (1 : ℝ) c))
  by_cases hNear : ∃ j ∈ s, dist x (root j) < r
  · obtain ⟨j, hj, hNearJ⟩ := hNear
    have hAway : ∀ i ∈ s.erase j, r ≤ dist x (root i) := by
      intro i hi
      have his := Finset.mem_of_mem_erase hi
      have hij := (Finset.mem_erase.mp hi).1
      by_contra h
      have heq := at_most_one_small_root_distance s root x hSeparated
        his hj (lt_of_not_ge h) hNearJ
      exact hij heq
    have hProdAway : r ^ (s.erase j).card ≤ ∏ i ∈ s.erase j, dist x (root i) := by
      simpa using Finset.prod_le_prod (fun _ _ => hr.le) hAway
    have hPow : r ^ s.card ≤ r ^ (s.erase j).card := by
      rw [← Finset.card_erase_add_one hj, pow_succ]
      exact mul_le_of_le_one_right (pow_nonneg hr.le _) hrOne
    have hOneFactor : min (1 : ℝ) c * Real.exp (-(κ * H)) ≤ dist x (root j) :=
      (mul_le_mul_of_nonneg_right (min_le_right (1 : ℝ) c) hExpNonneg).trans
        (hApprox j hj)
    calc
      separatedProductConstant c r s.card * Real.exp (-(κ * H)) =
          (min 1 c * Real.exp (-(κ * H))) * r ^ s.card := by
            unfold separatedProductConstant
            ring
      _ ≤ dist x (root j) * (∏ i ∈ s.erase j, dist x (root i)) := by
        exact mul_le_mul hOneFactor (hPow.trans hProdAway)
          (pow_nonneg hr.le _) (dist_nonneg)
      _ = ∏ i ∈ s, dist x (root i) :=
        Finset.mul_prod_erase s (fun i => dist x (root i)) hj
  · have hAway : ∀ i ∈ s, r ≤ dist x (root i) := by
      intro i hi
      exact le_of_not_gt (fun h => hNear ⟨i, hi, h⟩)
    have hProdAway : r ^ s.card ≤ ∏ i ∈ s, dist x (root i) := by
      simpa using Finset.prod_le_prod (fun _ _ => hr.le) hAway
    calc
      separatedProductConstant c r s.card * Real.exp (-(κ * H)) =
          (min 1 c * Real.exp (-(κ * H))) * r ^ s.card := by
            unfold separatedProductConstant
            ring
      _ ≤ r ^ s.card := mul_le_of_le_one_left (pow_nonneg hr.le _) hMinExpOne
      _ ≤ ∏ i ∈ s, dist x (root i) := hProdAway

/-- A uniform version for an arbitrary parameter set. Each root has its own
positive approximation constant; finiteness and distinctness produce one
constant valid for every parameter. Roth is an independent possible
producer of `hApprox`, not a hidden axiom of this statement. -/
theorem finite_root_product_bound {ι X Q : Type*} [MetricSpace X]
    (s : Finset ι) (root : ι → X) (point : Q → X) (height : Q → ℝ)
    {κ : ℝ} (hκ : 0 ≤ κ) (hHeight : ∀ q, 0 ≤ height q)
    (hDistinct : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → root i ≠ root j)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 < c i)
    (hApprox : ∀ q i, i ∈ s →
      c i * Real.exp (-(κ * height q)) ≤ dist (point q) (root i)) :
    ∃ C : ℝ, 0 < C ∧ ∀ q,
      C * Real.exp (-(κ * height q)) ≤ ∏ i ∈ s, dist (point q) (root i) := by
  obtain ⟨r, hr, hrOne, hSeparated⟩ := exists_root_separation_radius s root hDistinct
  obtain ⟨c₀, hc₀, hcle⟩ := exists_positive_uniform_lower_bound s c hc
  refine ⟨separatedProductConstant c₀ r s.card,
    separatedProductConstant_pos hc₀ hr s.card, ?_⟩
  intro q
  apply separated_root_product_lower_bound s root (point q) hc₀ hr hrOne hκ
    (hHeight q) hSeparated
  intro i hi
  exact (mul_le_mul_of_nonneg_right (hcle i hi)
    (Real.exp_pos (-(κ * height q))).le).trans (hApprox q i hi)

/-- The logarithmic consequence for a genuinely normalized section. Its
comparison with the metric root product is an explicit input. A one-sided
comparison suffices; equality is not needed. -/
theorem finite_root_section_proximity_bound {ι X Q : Type*} [MetricSpace X]
    (s : Finset ι) (root : ι → X) (point : Q → X) (height sectionNorm : Q → ℝ)
    {κ A : ℝ} (hκ : 0 ≤ κ) (hA : 0 < A) (hHeight : ∀ q, 0 ≤ height q)
    (hDistinct : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → root i ≠ root j)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 < c i)
    (hApprox : ∀ q i, i ∈ s →
      c i * Real.exp (-(κ * height q)) ≤ dist (point q) (root i))
    (hSection : ∀ q, A * (∏ i ∈ s, dist (point q) (root i)) ≤ sectionNorm q) :
    ∃ B : ℝ, ∀ q, 0 < sectionNorm q ∧ -Real.log (sectionNorm q) ≤ κ * height q + B := by
  obtain ⟨C, hC, hLower⟩ :=
    finite_root_product_bound s root point height hκ hHeight hDistinct c hc hApprox
  refine ⟨-Real.log (A * C), ?_⟩
  intro q
  have hL : (A * C) * Real.exp (-(κ * height q)) ≤ sectionNorm q := by
    calc
      (A * C) * Real.exp (-(κ * height q)) =
          A * (C * Real.exp (-(κ * height q))) := by ring
      _ ≤ A * (∏ i ∈ s, dist (point q) (root i)) :=
        mul_le_mul_of_nonneg_left (hLower q) hA.le
      _ ≤ sectionNorm q := hSection q
  have hPos := mul_pos (mul_pos hA hC) (Real.exp_pos (-(κ * height q)))
  have hLog := Real.log_le_log hPos hL
  rw [Real.log_mul (mul_pos hA hC).ne'
    (Real.exp_pos (-(κ * height q))).ne', Real.log_exp] at hLog
  exact ⟨hPos.trans_le hL, by linarith⟩

end ArithCoh.Parshin.PrymRothSlope
