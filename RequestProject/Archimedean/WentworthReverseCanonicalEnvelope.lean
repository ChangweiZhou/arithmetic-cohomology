module

public import RequestProject.Archimedean.WentworthReverseCollar49

set_option autoImplicit false

/-!
# W08 (4.1) canonical density: finite-dimensional domination

The four-block expression in WentworthReverseCanonical53 must have a
single t-independent integrable majorant before dominated convergence
can be applied on R_t. A pointwise bound for each normalized differential
coefficient and inverse-period entry yields a bound for EVERY finite
Hermitian block, not merely a bounded model matrix.

The compactness / plumbing assertions producing those coefficient
bounds still belong to Lemma 4.9 and (4.24), not to this pure estimate.
-/

@[expose] public noncomputable section
namespace ArithCoh.Archimedean.WentworthReverse

/-- A real Hermitian pairing of two complex numbers is bounded by
twice the product of their complex norms. (The factor 2 is deliberately
coarse, avoiding any convention about the associated Hermitian form.) -/
theorem hermitian_real_pair_bound (u v : ℂ) :
    |u.re * v.re + u.im * v.im| ≤ 2 * ‖u‖ * ‖v‖ := by
  have hRe : |u.re * v.re| ≤ ‖u‖ * ‖v‖ := by
    rw [abs_mul]
    calc
      |u.re| * |v.re| ≤ ‖u‖ * |v.re| :=
        mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm u) (abs_nonneg _)
      _ ≤ ‖u‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm v) (norm_nonneg u)
  have hIm : |u.im * v.im| ≤ ‖u‖ * ‖v‖ := by
    rw [abs_mul]
    calc
      |u.im| * |v.im| ≤ ‖u‖ * |v.im| :=
        mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm u) (abs_nonneg _)
      _ ≤ ‖u‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm v) (norm_nonneg u)
  calc
    |u.re * v.re + u.im * v.im| ≤
        |u.re * v.re| + |u.im * v.im| := abs_add_le _ _
    _ ≤ ‖u‖ * ‖v‖ + ‖u‖ * ‖v‖ := add_le_add hRe hIm
    _ = 2 * ‖u‖ * ‖v‖ := by ring

/-- A uniform entrywise matrix bound and uniform coefficient bounds
imply a bound on the full, nontruncated Hermitian double sum.
Finite-dimensionality matters: the analogous infinite statement would
need an additional summability hypothesis. -/
theorem realHermitianBlock_uniform_bound {m n : ℕ}
    (H : Fin m → Fin n → ℝ)
    (u : Fin m → ℂ) (v : Fin n → ℂ)
    (K U V : ℝ) (hK : 0 ≤ K) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hH : ∀ i j, |H i j| ≤ K)
    (hu : ∀ i, ‖u i‖ ≤ U)
    (hv : ∀ j, ‖v j‖ ≤ V) :
    |realHermitianBlock H u v| ≤
      (m : ℝ) * (n : ℝ) * (2 * K * U * V) := by
  have hTerm (i : Fin m) (j : Fin n) :
      |H i j *
        ((u i).re * (v j).re + (u i).im * (v j).im)| ≤
          K * (2 * U * V) := by
    have hUV : ‖u i‖ * ‖v j‖ ≤ U * V := by
      calc
        ‖u i‖ * ‖v j‖ ≤ U * ‖v j‖ :=
          mul_le_mul_of_nonneg_right (hu i) (norm_nonneg _)
        _ ≤ U * V := mul_le_mul_of_nonneg_left (hv j) hU
    have hInner : |(u i).re * (v j).re + (u i).im * (v j).im| ≤
        2 * U * V := by
      calc
        _ ≤ 2 * ‖u i‖ * ‖v j‖ := hermitian_real_pair_bound _ _
        _ = 2 * (‖u i‖ * ‖v j‖) := by ring
        _ ≤ 2 * (U * V) := mul_le_mul_of_nonneg_left hUV (by norm_num)
        _ = 2 * U * V := by ring
    calc
      |H i j * ((u i).re * (v j).re + (u i).im * (v j).im)| =
          |H i j| * |(u i).re * (v j).re + (u i).im * (v j).im| :=
          abs_mul _ _
      _ ≤ K * |(u i).re * (v j).re + (u i).im * (v j).im| :=
          mul_le_mul_of_nonneg_right (hH i j) (abs_nonneg _)
      _ ≤ K * (2 * U * V) :=
          mul_le_mul_of_nonneg_left hInner hK
  unfold realHermitianBlock
  calc
    |∑ i : Fin m, ∑ j : Fin n,
        H i j * ((u i).re * (v j).re + (u i).im * (v j).im)| ≤
      ∑ i : Fin m, |∑ j : Fin n,
        H i j * ((u i).re * (v j).re + (u i).im * (v j).im)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, ∑ j : Fin n,
        |H i j * ((u i).re * (v j).re + (u i).im * (v j).im)| := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin m, ∑ _j : Fin n, K * (2 * U * V) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact hTerm i j
    _ = (m : ℝ) * (n : ℝ) * (2 * K * U * V) := by
      simp [Finset.sum_const, nsmul_eq_mul]
      ring

end ArithCoh.Archimedean.WentworthReverse
end
