module

public import RequestProject.Archimedean.WentworthHarmonicThreeCircleDerivativeBounds
public import RequestProject.Archimedean.WentworthCircleAbsDSymmetric
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Tactic

set_option autoImplicit false

/-!
# ORIGINAL two-sided Haar Fourier H² from coefficient-level three-circle bounds

The paper's geometric three-circle Wronskian provides a pointwise
bound on |n|² times the nth TRUE signed Fourier coefficient. Passing
from those individual bounds to H² requires two independent tasks:
prove that the weighted sequence actually belongs to ℓ², and bound
its full ℓ² norm. Neither follows from L² density alone.

This producer carries out BOTH steps on the genuine probability-Haar
L² circle, using Mathlib's finite-sum Memℓp criterion and Parseval.
It uses a universal factor 2 from (x+y)² <= 2(x²+y²), not an
assumed multiplier norm.

No mode is discarded: n ranges over all signed integers and the
zero Fourier mode is included (its two-derivative contribution is 0).

Source-only proof candidate. Lean/lake compilation and recursive
axiom audit have deliberately not been run.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCircle

open scoped ENNReal Topology

/-- Actual two-sided Fourier H² summation. A pointwise weight-two
coefficient estimate yields membership of the TRUE |D| derivative
in the maximal |D| domain and a quantitative second-derivative
norm bound. Both the ℓ² existence and its norm estimate are proved
from finite Fourier coefficient sums, not supplied as premises. -/
theorem absD_second_mem_and_norm_sq_le_of_coeff_bound
    (f : absDDomain) (g h : H)
    (α β : ℝ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hCoeff : ∀ k : ℤ,
      frequency k ^ 2 * ‖coeff f.val k‖ ≤
        α * ‖coeff g k‖ + β * ‖coeff h k‖) :
    ∃ hf2 : absD f ∈ absDDomain,
      ‖absD ⟨absD f, hf2⟩‖ ^ 2 ≤
        2 * (α ^ 2 * ‖g‖ ^ 2 + β ^ 2 * ‖h‖ ^ 2) := by
  have hWeighted (k : ℤ) :
      ‖(frequency k : ℂ) * coeff (absD f) k‖ =
        frequency k ^ 2 * ‖coeff f.val k‖ := by
    rw [coeff_absD, norm_mul, norm_mul]
    have hn : ‖((frequency k : ℝ) : ℂ)‖ = frequency k := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (frequency_nonneg k)]
    rw [hn]
    ring
  have hTerm (k : ℤ) :
      ‖(frequency k : ℂ) * coeff (absD f) k‖ ^ 2 ≤
        2 * (α ^ 2 * ‖coeff g k‖ ^ 2 +
             β ^ 2 * ‖coeff h k‖ ^ 2) := by
    let X : ℝ := frequency k ^ 2 * ‖coeff f.val k‖
    let Y : ℝ := α * ‖coeff g k‖
    let Z : ℝ := β * ‖coeff h k‖
    have hX : 0 ≤ X :=
      mul_nonneg (sq_nonneg _) (norm_nonneg _)
    have hY : 0 ≤ Y := mul_nonneg hα (norm_nonneg _)
    have hZ : 0 ≤ Z := mul_nonneg hβ (norm_nonneg _)
    have hUpper : X ≤ Y + Z := hCoeff k
    have hSquare : X ^ 2 ≤ (Y + Z) ^ 2 :=
      (sq_le_sq₀ hX (add_nonneg hY hZ)).mpr hUpper
    have hTwo : (Y + Z) ^ 2 ≤ 2 * (Y ^ 2 + Z ^ 2) := by
      nlinarith [sq_nonneg (Y - Z)]
    calc
      ‖(frequency k : ℂ) * coeff (absD f) k‖ ^ 2 =
          X ^ 2 := by rw [hWeighted]
      _ ≤ (Y + Z) ^ 2 := hSquare
      _ ≤ 2 * (Y ^ 2 + Z ^ 2) := hTwo
      _ = 2 * (α ^ 2 * ‖coeff g k‖ ^ 2 +
          β ^ 2 * ‖coeff h k‖ ^ 2) := by
            dsimp only [Y, Z]
            ring
  have hFinite (s : Finset ℤ) :
      (∑ k ∈ s,
          ‖(frequency k : ℂ) * coeff (absD f) k‖ ^ 2) ≤
        2 * (α ^ 2 * ‖g‖ ^ 2 + β ^ 2 * ‖h‖ ^ 2) := by
    have hG : (∑ k ∈ s, ‖coeff g k‖ ^ 2) ≤ ‖g‖ ^ 2 := by
      have ht := lp.sum_rpow_le_norm_rpow
        (by norm_num : 0 < (2 : ENNReal).toReal) (transform g) s
      simpa only [show (2 : ENNReal).toReal = 2 by norm_num,
        transform.norm_map, Real.rpow_two, coeff] using ht
    have hH : (∑ k ∈ s, ‖coeff h k‖ ^ 2) ≤ ‖h‖ ^ 2 := by
      have ht := lp.sum_rpow_le_norm_rpow
        (by norm_num : 0 < (2 : ENNReal).toReal) (transform h) s
      simpa only [show (2 : ENNReal).toReal = 2 by norm_num,
        transform.norm_map, Real.rpow_two, coeff] using ht
    calc
      (∑ k ∈ s,
          ‖(frequency k : ℂ) * coeff (absD f) k‖ ^ 2) ≤
        ∑ k ∈ s,
          2 * (α ^ 2 * ‖coeff g k‖ ^ 2 +
            β ^ 2 * ‖coeff h k‖ ^ 2) := by
              apply Finset.sum_le_sum
              intro k _
              exact hTerm k
      _ = 2 * (α ^ 2 * (∑ k ∈ s, ‖coeff g k‖ ^ 2) +
          β ^ 2 * (∑ k ∈ s, ‖coeff h k‖ ^ 2)) := by
            rw [Finset.mul_sum, Finset.mul_sum,
              ← Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 2 * (α ^ 2 * ‖g‖ ^ 2 + β ^ 2 * ‖h‖ ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 2)
            exact add_le_add
              (mul_le_mul_of_nonneg_left hG (sq_nonneg α))
              (mul_le_mul_of_nonneg_left hH (sq_nonneg β))
  have hf2 : absD f ∈ absDDomain := by
    change Memℓp (fun k : ℤ =>
      (frequency k : ℂ) * coeff (absD f) k) (2 : ENNReal)
    apply memℓp_gen' (C :=
      2 * (α ^ 2 * ‖g‖ ^ 2 + β ^ 2 * ‖h‖ ^ 2))
    intro s
    simpa only [show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_two] using
      hFinite s
  have hSummable :
      Summable (fun k : ℤ =>
        ‖(frequency k : ℂ) * coeff (absD f) k‖ ^ 2) := by
    have hm : Memℓp (fun k : ℤ =>
        (frequency k : ℂ) * coeff (absD f) k) (2 : ENNReal) := hf2
    have hs := (memℓp_gen_iff
      (p := (2 : ENNReal)) (by norm_num : 0 < (2 : ENNReal).toReal)).mp hm
    simpa only [show (2 : ENNReal).toReal = 2 by norm_num, Real.rpow_two] using hs
  have hNorm :
      ‖absD ⟨absD f, hf2⟩‖ ^ 2 =
        ∑' k : ℤ,
          ‖(frequency k : ℂ) * coeff (absD f) k‖ ^ 2 := by
    rw [norm_sq_eq]
    apply tsum_congr
    intro k
    rw [coeff_absD]
  refine ⟨hf2, ?_⟩
  rw [hNorm]
  exact hSummable.tsum_le_of_sum_le hFinite

end ArithCoh.Archimedean.WentworthCircle

namespace ArithCoh.Archimedean.WentworthCollar

open WentworthCircle Set
open scoped ContDiff Topology

/-- The ACTUAL original smooth harmonic collar has an H² boundary
trace at every strictly interior circle, and its genuine second
Fourier derivative is quantitatively controlled by the two
physical endpoint circle L² norms. No completed geometric
boundary extension or model continuation is used. -/
theorem harmonicCollar_boundaryTrace_H2_threeCircle
    (u : Plane → ℝ) (hu : ContDiff ℝ 2 u)
    (hper : ∀ t, Function.Periodic (fun θ => u (t, θ))
      (2 * Real.pi))
    (a b c : ℝ) (hab : a < b) (hbc : b < c)
    (hharm : ∀ p ∈ Set.Icc (a, 0) (c, 2 * Real.pi),
      laplace u p = 0) :
    let f : absDDomain :=
      ⟨boundaryTrace u hu hper b,
        boundaryTrace_mem_absDDomain u hu hper b⟩
    ∃ hf2 : absD f ∈ absDDomain,
      ‖absD ⟨absD f, hf2⟩‖ ^ 2 ≤
        2 * (((4 / (b - a) ^ 2) ^ 2) *
               ‖boundaryTrace u hu hper a‖ ^ 2 +
             ((4 / (c - b) ^ 2) ^ 2) *
               ‖boundaryTrace u hu hper c‖ ^ 2) := by
  dsimp only
  let f : absDDomain :=
    ⟨boundaryTrace u hu hper b,
      boundaryTrace_mem_absDDomain u hu hper b⟩
  have hα : 0 ≤ 4 / (b - a) ^ 2 := by positivity
  have hβ : 0 ≤ 4 / (c - b) ^ 2 := by positivity
  apply absD_second_mem_and_norm_sq_le_of_coeff_bound
    f (boundaryTrace u hu hper a) (boundaryTrace u hu hper c)
    (4 / (b - a) ^ 2) (4 / (c - b) ^ 2) hα hβ
  intro k
  exact harmonicCollar_coeff_threeCircle_second_derivative_all
    u hu hper a b c hab hbc hharm k

end ArithCoh.Archimedean.WentworthCollar
end
