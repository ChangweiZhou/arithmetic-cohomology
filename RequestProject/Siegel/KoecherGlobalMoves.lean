import RequestProject.Siegel.KoecherDensity

/-! # Moves for the global argument

With `G(A, B) = f(i A Aᵀ + B)` (`siegelG`), curve constancy for real data gives
* `siegelG_shift_sum`: `G(A, B + Σ μ_k A E_{kk} Aᵀ) = G(A, B)`;
* `siegelG_scale_diag`: `G(A · diag(c), B) = G(A, B)` for `c > 0`;
plus the real spectral theorem `siegel_spectral`.
-/

open Matrix Complex

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

/-- Real spectral theorem: `S = O Λ Oᵀ` with `O Oᵀ = 1`. -/
theorem siegel_spectral {S : Matrix (Fin g) (Fin g) ℝ} (hS : S.IsHermitian) :
    ∃ O : Matrix (Fin g) (Fin g) ℝ, O * Oᵀ = 1 ∧ S = O * diagonal hS.eigenvalues * Oᵀ := by
  refine ⟨(hS.eigenvectorUnitary : Matrix (Fin g) (Fin g) ℝ), ?_, ?_⟩
  · have := Unitary.coe_mul_star_self hS.eigenvectorUnitary
    rwa [Unitary.coe_star, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · have := hS.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] at this
    convert this using 3

/-- `G(A, B) = f(i A Aᵀ + B)`. -/
def siegelG (f : (Fin g → Fin g → ℂ) → ℂ) (A B : Matrix (Fin g) (Fin g) ℝ) : ℂ :=
  f (Complex.I • siegelCast (A * Aᵀ) + siegelCast B)

theorem siegelCurvePt_I (k : Fin g) (A X : Matrix (Fin g) (Fin g) ℝ) :
    siegelCurvePt k Complex.I (A, X) = Complex.I • siegelCast (A * Aᵀ) + siegelCast (X + Xᵀ) := by
  simp only [siegelCurvePt, siegelBase, sub_self, zero_smul, add_zero, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul, siegelCast_mul, siegelCast_transpose]

theorem siegelCurvePt_shift (k : Fin g) (A X : Matrix (Fin g) (Fin g) ℝ) (x : ℝ) :
    siegelCurvePt k (x + Complex.I) (A, X) = Complex.I • siegelCast (A * Aᵀ) +
      siegelCast (X + Xᵀ + x • (A * single k k 1 * Aᵀ)) := by
  have hc : siegelCast (x • (A * single k k (1:ℝ) * Aᵀ)) =
      (x : ℂ) • (siegelCast A * single k k 1 * (siegelCast A)ᵀ) := by
    rw [← siegelCast_transpose, show (single k k (1:ℂ)) = siegelCast (single k k 1) by
      ext; simp [single_apply]; split_ifs <;> simp, ← siegelCast_mul, ← siegelCast_mul]
    ext; simp
  rw [siegelCast_add _ (x • _), hc]
  simp only [siegelCurvePt, siegelBase, add_sub_cancel_right, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, siegelCast_mul, siegelCast_transpose]
  abel

theorem siegel_diag_sq (k : Fin g) (s : ℝ) :
    (1 + (s - 1) • single k k (1:ℝ)) * (1 + (s - 1) • single k k 1)ᵀ =
      1 + (s ^ 2 - 1) • single k k 1 := by
  simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul, transpose_single,
    Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
    Matrix.mul_smul, single_mul_single_same, mul_one, smul_smul]
  module

theorem siegelCurvePt_scale (k : Fin g) (A X : Matrix (Fin g) (Fin g) ℝ) {s : ℝ} :
    siegelCurvePt k (Complex.I * ((s ^ 2 : ℝ) : ℂ)) (A, X) =
      Complex.I • siegelCast ((A * (1 + (s - 1) • single k k 1)) *
        (A * (1 + (s - 1) • single k k 1))ᵀ) + siegelCast (X + Xᵀ) := by
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (1 + _), siegel_diag_sq]
  have hc : siegelCast (A * (1 + (s ^ 2 - 1) • single k k (1:ℝ)) * Aᵀ) =
      siegelCast A * (1 + (((s ^ 2 : ℝ) : ℂ) - 1) • single k k 1) * (siegelCast A)ᵀ := by
    rw [← siegelCast_transpose, siegelCast_mul, siegelCast_mul]
    congr 2; ext a b; by_cases h : a = b <;> simp [h, single_apply, Matrix.one_apply] <;>
      split_ifs <;> simp
  rw [← Matrix.mul_assoc, hc]
  simp only [siegelCurvePt, siegelBase]
  congr 1
  rw [show Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ) + (Complex.I * ((s ^ 2 : ℝ) : ℂ) -
      Complex.I) • single k k 1 = Complex.I • (1 + (((s ^ 2 : ℝ) : ℂ) - 1) • single k k 1) by
      module]
  rw [Matrix.mul_smul, Matrix.smul_mul]


theorem siegel_half_symm {B : Matrix (Fin g) (Fin g) ℝ} (hB : Bᵀ = B) :
    ((1/2 : ℝ) • B) + ((1/2 : ℝ) • B)ᵀ = B := by
  rw [Matrix.transpose_smul, hB, ← add_smul]; norm_num


theorem siegel_single_conj_symm (A : Matrix (Fin g) (Fin g) ℝ) (k : Fin g) :
    (A * single k k (1:ℝ) * Aᵀ)ᵀ = A * single k k 1 * Aᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, transpose_single, Matrix.transpose_transpose,
    Matrix.mul_assoc]


theorem siegel_diag_insert (c : Fin g → ℝ) {s : Finset (Fin g)} {k : Fin g} (hk : k ∉ s) :
    diagonal (fun a => if a ∈ insert k s then c a else 1) =
      diagonal (fun a => if a ∈ s then c a else 1) * (1 + (c k - 1) • single k k 1) := by
  ext a b
  by_cases h : a = b
  · subst h
    by_cases hak : a = k
    · subst hak; simp [hk, Matrix.mul_apply, diagonal, single_apply, Matrix.one_apply]
    · simp [hak, Matrix.mul_apply, diagonal, single_apply, Matrix.one_apply, Finset.mem_insert]
      split_ifs <;> simp_all
  · simp [h, Matrix.mul_apply, diagonal, single_apply, Matrix.one_apply]
    split_ifs <;> first | rfl | (rename_i hh; exact absurd (hh.1.symm.trans hh.2) h) | simp_all


section Moves

variable {N : ℕ} (hN : 0 < N) {f : (Fin g → Fin g → ℂ) → ℂ} (hf : SiegelHolo f)
  (hm : IsSiegelMultInv N f) (hpart : ∀ k : Fin g, ∃ j, j ≠ k)
include hN hf hm hpart

theorem siegelG_shift {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.det ≠ 0)
    {B : Matrix (Fin g) (Fin g) ℝ} (hB : Bᵀ = B) (k : Fin g) (x : ℝ) :
    siegelG f A (B + x • (A * single k k 1 * Aᵀ)) = siegelG f A B := by
  obtain ⟨j, hj⟩ := hpart k
  have := siegel_curve_real hN hf hm (i := k) (j := j) hj.symm (t := x + Complex.I)
    (by simp) (p := (A, (1/2 : ℝ) • B)) hA
  rw [siegelCurvePt_shift, siegelCurvePt_I, siegel_half_symm hB] at this
  exact this

theorem siegelG_scale {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.det ≠ 0)
    {B : Matrix (Fin g) (Fin g) ℝ} (hB : Bᵀ = B) (k : Fin g) {s : ℝ} (hs : 0 < s) :
    siegelG f (A * (1 + (s - 1) • single k k 1)) B = siegelG f A B := by
  obtain ⟨j, hj⟩ := hpart k
  have := siegel_curve_real hN hf hm (i := k) (j := j) hj.symm
    (t := Complex.I * ((s ^ 2 : ℝ) : ℂ)) (by simp [← Complex.ofReal_pow]; exact pow_pos hs 2) (p := (A, (1/2 : ℝ) • B)) hA
  rw [siegelCurvePt_scale, siegelCurvePt_I, siegel_half_symm hB] at this
  exact this

theorem siegelG_shift_sum {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.det ≠ 0) (μ : Fin g → ℝ)
    (s : Finset (Fin g)) {B : Matrix (Fin g) (Fin g) ℝ} (hB : Bᵀ = B) :
    siegelG f A (B + ∑ k ∈ s, μ k • (A * single k k 1 * Aᵀ)) = siegelG f A B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, add_comm (μ k • _), ← add_assoc]
    have hsym : (B + ∑ k ∈ s, μ k • (A * single k k 1 * Aᵀ))ᵀ =
        B + ∑ k ∈ s, μ k • (A * single k k 1 * Aᵀ) := by
      rw [Matrix.transpose_add, hB, Matrix.transpose_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.transpose_smul, siegel_single_conj_symm]
    rw [siegelG_shift hN hf hm hpart hA hsym, ih]

theorem siegelG_scale_diag {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.det ≠ 0) {c : Fin g → ℝ}
    (hc : ∀ k, 0 < c k) (s : Finset (Fin g)) {B : Matrix (Fin g) (Fin g) ℝ} (hB : Bᵀ = B) :
    siegelG f (A * diagonal (fun a => if a ∈ s then c a else 1)) B = siegelG f A B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have hdet : (A * diagonal (fun a => if a ∈ s then c a else 1)).det ≠ 0 := by
      rw [Matrix.det_mul, Matrix.det_diagonal]
      refine mul_ne_zero hA (Finset.prod_ne_zero_iff.mpr fun a _ => ?_)
      split_ifs <;> [exact (hc a).ne'; exact one_ne_zero]
    rw [siegel_diag_insert c hk, ← Matrix.mul_assoc, siegelG_scale hN hf hm hpart hdet hB k (hc k), ih]

end Moves

end ArithCoh.Siegel
