import RequestProject.Siegel.SiegelIota

/-! # The genus-2 slice used in the Koecher argument

`koecherZ i j z w` (`i ≠ j`): `z` at `(i,i)`, `w` at `(i,j), (j,i)`, `i` elsewhere on the
diagonal. It lies in `𝔥_g` when `(Im w)² < Im z` (`koecherZ_mem`), and the unipotent
`diag(1 + m E_{ij}, (1 - m E_{ij})ᵀ) ∈ Γ_g(N)` (`N ∣ m`) acts on it by
`(z, w) ↦ (z + 2mw + m² i, w + m i)` (`siegelAct_unipZ`).
-/

open Matrix Complex

noncomputable section
namespace ArithCoh.Siegel

variable {g : ℕ}

/-- The genus-2 slice: `z` at `(i,i)`, `w` at `(i,j),(j,i)`, `i` elsewhere on the diagonal. -/
def koecherZ (i j : Fin g) (z w : ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  Complex.I • 1 + (z - Complex.I) • single i i 1 + w • (single i j 1 + single j i 1)

theorem koecherZ_zero (i j : Fin g) (z : ℂ) : koecherZ i j z 0 = siegelBase i z := by
  simp [koecherZ, siegelBase]

theorem koecherZ_transpose (i j : Fin g) (z w : ℂ) : (koecherZ i j z w)ᵀ = koecherZ i j z w := by
  simp only [koecherZ, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_one,
    transpose_single]
  module

theorem koecherZ_add_z (i j : Fin g) (z w : ℂ) (t : ℂ) :
    koecherZ i j z w + t • single i i 1 = koecherZ i j (z + t) w := by
  simp only [koecherZ]; module

theorem koecherZ_add_w (i j : Fin g) (z w : ℂ) (t : ℂ) :
    koecherZ i j z w + t • (single i j 1 + single j i 1) = koecherZ i j z (w + t) := by
  simp only [koecherZ]; module

/-- The unipotent `U = 1 + s E_{ij}` acts on the slice by
`(z, w) ↦ (z + 2sw + s² i, w + s i)`. -/
theorem koecherZ_unipotent {i j : Fin g} (hij : i ≠ j) (s : ℂ) (z w : ℂ) :
    (1 + s • single i j 1) * koecherZ i j z w * (1 + s • single i j 1)ᵀ =
      koecherZ i j (z + 2 * s * w + s ^ 2 * Complex.I) (w + s * Complex.I) := by
  have e1 : single i j (1:ℂ) * single i i 1 = 0 := single_mul_single_of_ne 1 i j i hij.symm 1
  have e2 : single i j (1:ℂ) * single i j 1 = 0 := single_mul_single_of_ne 1 i j i hij.symm 1
  have e3 : single i i (1:ℂ) * single j i 1 = 0 := single_mul_single_of_ne 1 i i j hij 1
  have e4 : single j i (1:ℂ) * single j i 1 = 0 := single_mul_single_of_ne 1 j i j hij 1
  simp only [e1, e2, e3, e4, koecherZ, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    transpose_single, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, single_mul_single_same, mul_one,
    smul_zero, add_zero, zero_add]
  module


section Unip

variable {R : Type} [CommRing R]

theorem siegel_unip_mul {i j : Fin g} (hij : i ≠ j) (s : R) :
    (1 + s • single i j (1:R)) * (1 - s • single i j 1) = 1 := by
  have e : single i j (1:R) * single i j 1 = 0 := single_mul_single_of_ne 1 i j i hij.symm 1
  rw [Matrix.add_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, e, smul_zero, smul_zero, sub_zero]
  abel

end Unip

theorem siegelCast_unip (i j : Fin g) (s : ℝ) :
    siegelCast (1 + s • single i j (1:ℝ)) = 1 + (s : ℂ) • single i j 1 := by
  ext a b; by_cases h : a = b <;> simp [h, single_apply, Matrix.one_apply] <;> split_ifs <;> simp

/-- The real unipotent action on the slice. -/
theorem siegelAct_unip {i j : Fin g} (hij : i ≠ j) (s : ℝ) (z w : ℂ) :
    siegelAct (siegelRotR (1 + s • single i j (1:ℝ)) (1 - s • single i j 1)) (koecherZ i j z w) =
      koecherZ i j (z + 2 * s * w + s ^ 2 * Complex.I) (w + s * Complex.I) := by
  rw [siegelAct_rotR (siegel_unip_mul hij s), siegelCast_unip, koecherZ_unipotent hij]

/-- **The slice lies in `𝔥_g`** when `(Im w)² < Im z`. -/
theorem koecherZ_mem {i j : Fin g} (hij : i ≠ j) {z w : ℂ} (h : w.im ^ 2 < z.im) :
    koecherZ i j z w ∈ siegelSpace g := by
  set v := w.im
  set z' : ℂ := z - 2 * v * w.re - v ^ 2 * Complex.I
  have hz' : 0 < z'.im := by simp [z', ← Complex.ofReal_pow]; nlinarith
  have hbase := siegelBase_mem i hz'
  have hB : (w.re • (single i j (1:ℝ) + single j i 1))ᵀ = w.re • (single i j 1 + single j i 1) := by
    simp [Matrix.transpose_add, transpose_single, add_comm]
  have h1 := siegelAct_mem (siegelTransR_mem hB) hbase
  rw [siegelAct_transR] at h1
  have e1 : siegelBase i z' + siegelCast (w.re • (single i j (1:ℝ) + single j i 1)) =
      koecherZ i j z' (w.re : ℂ) := by
    have hc : siegelCast (w.re • (single i j (1:ℝ) + single j i 1)) =
        (w.re : ℂ) • (single i j 1 + single j i 1) := by
      ext a b; simp only [siegelCast, Matrix.map_apply, Matrix.smul_apply, Matrix.add_apply,
        single_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hc, siegelBase, koecherZ]
  rw [e1] at h1
  have h2 := siegelAct_mem (siegelRotR_mem (siegel_unip_mul hij v)) h1
  rw [siegelAct_unip hij] at h2
  convert h2 using 2
  · simp [z']; ring_nf
  · exact (Complex.re_add_im w).symm

/-- Integer unipotents. -/
def siegelUnipZ (i j : Fin g) (m : ℤ) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ :=
  siegelRotR (1 + m • single i j (1:ℤ)) (1 - m • single i j 1)

theorem siegelUnipZ_mem_gamma {i j : Fin g} (hij : i ≠ j) {N : ℕ} {m : ℤ} (hm : (N : ℤ) ∣ m) :
    siegelUnipZ i j m ∈ siegelGamma g N := by
  refine siegelRotR_mem_gamma (siegel_unip_mul hij m) (fun a b => ?_) (fun a b => ?_) <;>
    simp [single_apply] <;> split_ifs <;> simp [hm]

theorem siegelAct_unipZ {i j : Fin g} (hij : i ≠ j) (m : ℤ) (z w : ℂ) :
    siegelAct (siegelIntCast (siegelUnipZ i j m)) (koecherZ i j z w) =
      koecherZ i j (z + 2 * m * w + (m : ℂ) ^ 2 * Complex.I) (w + m * Complex.I) := by
  have : siegelIntCast (siegelUnipZ i j m) =
      siegelRotR (1 + (m : ℝ) • single i j (1:ℝ)) (1 - (m : ℝ) • single i j 1) := by
    rw [siegelUnipZ, siegelIntCast_rotR]
    congr 1 <;> ext a b <;> by_cases h : a = b <;> simp [h, single_apply]
  rw [this, siegelAct_unip hij]; push_cast; rfl

end ArithCoh.Siegel
