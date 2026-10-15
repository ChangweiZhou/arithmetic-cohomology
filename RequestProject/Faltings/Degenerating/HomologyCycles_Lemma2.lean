module

public import RequestProject.Faltings.Degenerating.HomologyCycles_Forms
public import Mathlib.Tactic

/-!
# Homology and cycles — `b_s` and inner product (§4, lemmas 2)

`coord_dual`, `bs_pos_of_large`, `inner_conj_symm`.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators
noncomputable section

namespace ArithCoh.Faltings.Degenerating.HomologyCycles

/-- The dual basis recovers coordinates. -/
public theorem Section4Data.coord_dual (D : Section4Data)
    (x : Fin D.r → ℝ) (j : Fin D.r) :
    D.coord x (D.chosenEdges j) = x j := by
  unfold Section4Data.coord
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · show x j * D.rho j (D.chosenEdges j) = x j
    rw [D.dualBasis j j, if_pos rfl]; ring
  · intro k _ hkj
    show x k * D.rho k (D.chosenEdges j) = 0
    rw [D.dualBasis k j, if_neg hkj]; ring

/-- `b_s` is positive definite for large node parameters. -/
public theorem Section4Data.bs_pos_of_large (D : Section4Data)
    {x : Fin D.r → ℝ} (hx : x ≠ 0) :
    ∃ S₀ : ℝ, 0 < S₀ ∧ ∀ hse : ∀ e : Fin D.nE, S₀ ≤ D.se e,
      0 < D.bs x x := by
  obtain ⟨C, hC⟩ := D.bs_corr_bounded
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hS0nn : (0 : ℝ) ≤ |C| / Real.pi + 1 := by
    have h := div_nonneg (abs_nonneg C) (le_of_lt hpi); linarith
  refine ⟨|C| / Real.pi + 1,
    by have h := div_nonneg (abs_nonneg C) hpi.le; linarith, fun hse => ?_⟩
  have h2sq : 0 < ∑ k : Fin D.r, (x k) ^ 2 := by
    obtain ⟨k₀, hk₀⟩ : ∃ k₀, x k₀ ≠ 0 := by
      by_contra h; push_neg at h; exact hx (funext h)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hk₀)
      (Finset.single_le_sum (fun k _ => sq_nonneg (x k)) (Finset.mem_univ k₀))
  have h2sq_nn : 0 ≤ ∑ k : Fin D.r, (x k) ^ 2 :=
    Finset.sum_nonneg (fun k _ => sq_nonneg (x k))
  -- main term dominates on the chosen edges via the dual basis
  have hmain : 2 * Real.pi * (|C| / Real.pi + 1) * ∑ k : Fin D.r, (x k) ^ 2
      ≤ ∑ e : Fin D.nE, 2 * Real.pi * D.se e * (D.coord x e) ^ 2 := by
    have h1 : ∀ j : Fin D.r,
        2 * Real.pi * (|C| / Real.pi + 1) * (x j) ^ 2
          ≤ 2 * Real.pi * D.se (D.chosenEdges j) * (D.coord x (D.chosenEdges j)) ^ 2 := by
      intro j
      rw [D.coord_dual x j]
      have hle : |C| / Real.pi + 1 ≤ D.se (D.chosenEdges j) := hse _
      have hnn : (0 : ℝ) ≤ (x j) ^ 2 := sq_nonneg _
      calc 2 * Real.pi * (|C| / Real.pi + 1) * (x j) ^ 2
          = (2 * Real.pi * (|C| / Real.pi + 1)) * (x j) ^ 2 := by ring
        _ ≤ (2 * Real.pi * D.se (D.chosenEdges j)) * (x j) ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hle (by positivity)) hnn
        _ = 2 * Real.pi * D.se (D.chosenEdges j) * (x j) ^ 2 := by ring
    calc 2 * Real.pi * (|C| / Real.pi + 1) * ∑ k : Fin D.r, (x k) ^ 2
        = ∑ j : Fin D.r, 2 * Real.pi * (|C| / Real.pi + 1) * (x j) ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ ∑ j : Fin D.r,
            2 * Real.pi * D.se (D.chosenEdges j) * (D.coord x (D.chosenEdges j)) ^ 2 :=
          Finset.sum_le_sum (fun j _ => h1 j)
      _ = ∑ e ∈ Finset.image D.chosenEdges Finset.univ,
            2 * Real.pi * D.se e * (D.coord x e) ^ 2 := by
          rw [Finset.sum_image
            (fun a _ b _ hab => D.chosenEdges_injective hab)]
      _ ≤ ∑ e : Fin D.nE, 2 * Real.pi * D.se e * (D.coord x e) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun e _ _ =>
            mul_nonneg (mul_nonneg (by positivity) (le_trans hS0nn (hse e)))
              (sq_nonneg _))
  have hcorr_lo : -(C * ∑ k : Fin D.r, (x k) ^ 2) ≤ D.bs_corr x x :=
    (abs_le.mp (hC x)).1
  -- `2π·S₀ − C > 0` since `2π·(|C|/π) = 2|C|`
  have hge : (0 : ℝ) < 2 * Real.pi * (|C| / Real.pi + 1) - C := by
    have h1 : 2 * Real.pi * (|C| / Real.pi) = 2 * |C| := by
      have hne : Real.pi ≠ 0 := ne_of_gt hpi
      field_simp
    have h2 : (0 : ℝ) ≤ |C| - C := sub_nonneg.mpr (le_abs_self C)
    have habs : (0 : ℝ) ≤ |C| := abs_nonneg C
    nlinarith
  have hMS : (2 * Real.pi * (|C| / Real.pi + 1) - C) * ∑ k : Fin D.r, (x k) ^ 2
      ≤ (∑ e : Fin D.nE, 2 * Real.pi * D.se e * (D.coord x e) ^ 2)
        + D.bs_corr x x := by
    nlinarith [hmain, hcorr_lo, h2sq_nn]
  have hpos : 0 < (2 * Real.pi * (|C| / Real.pi + 1) - C) * ∑ k : Fin D.r, (x k) ^ 2 :=
    mul_pos hge h2sq
  simp only [Section4Data.coord] at hMS
  rw [D.bs_asymptotic]
  linarith

/-- Conjugate symmetry of the `L^2` inner product. -/
public theorem Section4Data.inner_conj_symm (D : Section4Data)
    (d₁ d₂ : CycleShape.ABIdx D.toCycleShape) :
    D.inner d₂ d₁ = starRingEnd ℂ (D.inner d₁ d₂) := by
  have hT : ∀ c : CycleShape.ABIdx D.toCycleShape,
      (D.Aper d₂ c * starRingEnd ℂ (D.Bper d₁ c) -
       D.Bper d₂ c * starRingEnd ℂ (D.Aper d₁ c))
      = -starRingEnd ℂ (D.Aper d₁ c * starRingEnd ℂ (D.Bper d₂ c) -
        D.Bper d₁ c * starRingEnd ℂ (D.Aper d₂ c)) := by
    intro c
    simp only [map_sub, map_mul, Complex.conj_conj]
    ring
  rw [D.riemannBilinear d₂ d₁, D.riemannBilinear d₁ d₂]
  simp only [map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal,
    map_sum, hT, Finset.sum_neg_distrib]
  ring

end ArithCoh.Faltings.Degenerating.HomologyCycles
