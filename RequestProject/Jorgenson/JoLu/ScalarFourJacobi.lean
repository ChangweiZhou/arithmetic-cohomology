module

public import RequestProject.Jorgenson.JoLu.ScalarSchurOp
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# R3e split for a frame of any finite size: Jacobi's formula and the Schur trace identity

`JoLu.ScalarSchurOp` proves the infinite-dimensional Schur trace identity for a `Fin 2` frame,
using the hand-proved 2×2 Jacobi formula. Mathlib has no Jacobi formula, so this file proves it
for square matrices over any `Fintype` index (Leibniz expansion + cramer/adjugate) and then
re-runs the `ScalarSchurOp` argument for an orthonormal frame `e : ι → B` of any finite size
(intended: `ι = Fin 4`, the real and imaginary constants on both cut circles):

* **`hasDerivAt_det`**: `(det f)′ = Σₖ det (f with column k replaced by f′ column k)`;
* **`hasDerivAt_det_eq_trace_adjugate`**: `(det f)′ = Tr(adj f · f′)`;
* **`hasDerivAt_log_det`** (Jacobi): `(log det f)′ = Tr(f⁻¹ f′)` when `det f ≠ 0`;
* **`hasDerivAt_log_det_schurMat`**, **`trace_inv_mul_deriv_eq`**: the Schur trace identity
  `Tr(R⁻¹R′) = Tr(G R′) + (log det s)′` for any finite orthonormal frame.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarFour

open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.JoLu.ScalarSchurOp
open Equiv

section Jacobi

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `det` of a matrix with column `k` replaced by `b`, Leibniz form. -/
theorem det_updateCol_eq_sum (A : Matrix ι ι ℝ) (k : ι) (b : ι → ℝ) :
    (A.updateCol k b).det =
      ∑ σ : Perm ι, (Perm.sign σ : ℝ) * ((∏ j ∈ Finset.univ.erase k, A (σ j) j) * b (σ k)) := by
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  congr 1
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k), mul_comm]
  congr 1
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Matrix.updateCol_apply, if_neg (Finset.ne_of_mem_erase hj)]
  · rw [Matrix.updateCol_apply, if_pos rfl]

/-- **Derivative of `det` along a differentiable matrix family** (column form). -/
theorem hasDerivAt_det {f : ℝ → Matrix ι ι ℝ} {f' : Matrix ι ι ℝ} {x : ℝ}
    (hf : ∀ i j, HasDerivAt (fun y => f y i j) (f' i j) x) :
    HasDerivAt (fun y => (f y).det) (∑ k, ((f x).updateCol k (fun i => f' i k)).det) x := by
  have h : HasDerivAt (fun y => ∑ σ : Perm ι, (Perm.sign σ : ℝ) * ∏ i, f y (σ i) i)
      (∑ σ : Perm ι, (Perm.sign σ : ℝ) *
        ∑ k, (∏ j ∈ Finset.univ.erase k, f x (σ j) j) • f' (σ k) k) x := by
    refine HasDerivAt.fun_sum fun σ _ => ?_
    refine HasDerivAt.const_mul _ ?_
    exact HasDerivAt.fun_finset_prod fun i _ => hf (σ i) i
  simp_rw [Matrix.det_apply' (f _)]
  convert h using 1
  simp_rw [det_updateCol_eq_sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem sum_det_updateCol_eq_trace (A f' : Matrix ι ι ℝ) :
    ∑ k, (A.updateCol k (fun i => f' i k)).det = Matrix.trace (A.adjugate * f') := by
  simp_rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- `(det f)′ = Tr(adj f · f′)`. -/
theorem hasDerivAt_det_eq_trace_adjugate {f : ℝ → Matrix ι ι ℝ} {f' : Matrix ι ι ℝ} {x : ℝ}
    (hf : ∀ i j, HasDerivAt (fun y => f y i j) (f' i j) x) :
    HasDerivAt (fun y => (f y).det) (Matrix.trace ((f x).adjugate * f')) x := by
  rw [← sum_det_updateCol_eq_trace]
  exact hasDerivAt_det hf

/-- **Jacobi's formula**: `(log det f)′ = Tr(f⁻¹ f′)` when `det f(x) ≠ 0`. -/
theorem hasDerivAt_log_det {f : ℝ → Matrix ι ι ℝ} {f' : Matrix ι ι ℝ} {x : ℝ}
    (hf : ∀ i j, HasDerivAt (fun y => f y i j) (f' i j) x) (hd : (f x).det ≠ 0) :
    HasDerivAt (fun y => Real.log (f y).det) (Matrix.trace ((f x)⁻¹ * f')) x := by
  convert (hasDerivAt_det_eq_trace_adjugate hf).log hd using 1
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
    div_eq_inv_mul]

end Jacobi

/-! ### The Schur trace identity for any finite frame -/

section Ops

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → B}
  {R : ℝ → B →L[ℝ] B} {R' : B →L[ℝ] B} {x : ℝ}

/-- **The infinite-dimensional Schur trace identity, any finite frame.** For `R` differentiable
at `x`, `R(x)` invertible, `R′(x)` nuclear and `R_⊥(x)` invertible, `e : ι → B` orthonormal:
`det s(x) ≠ 0` and `(log det s)′(x) = Tr(R⁻¹R′) − Tr(G R′)`. -/
theorem hasDerivAt_log_det_schurMat (he : Orthonormal ℝ e)
    (hR : HasDerivAt R R' x) (hR' : IsNuclear R') {Rinv : B →L[ℝ] B}
    (h1 : Rinv * R x = 1) (h2 : R x * Rinv = 1) (hM : IsUnit (bordered e (R x))) :
    (schurMat e R x).det ≠ 0 ∧
    HasDerivAt (fun y => Real.log (schurMat e R y).det)
      (trace (Rinv * R') - trace (perpInv e (R x) * R')) x := by
  have hP := proj_mul_proj he
  have hNM := Ring.inverse_mul_cancel _ hM
  have hMN := Ring.mul_inverse_cancel _ hM
  have hs := hasDerivAt_schurOp he hR hM
  set P := proj e with hPdef
  set N := Ring.inverse (bordered e (R x)) with hNdef
  set G := N - P with hGdef
  set S := P * Rinv * P with hSdef
  set W := (1 - R x * G) * R' * (1 - G * R x) with hWdef
  have hsS : schurOp e (R x) * S = P := schur_mul_blockInv hP hNM hMN h1 h2
  have hPS : P * S = S := by rw [hSdef, ← mul_assoc, ← mul_assoc, hP]
  have hPW : P * W = W := by
    rw [hWdef, ← mul_assoc, ← mul_assoc, proj_mul_one_sub_RG hP hNM hMN]
  have hWP : W * P = W := by rw [hWdef, mul_assoc, one_sub_GR_mul_proj hP hNM hMN]
  have hmat : schurMat e R x * opMat e S = 1 := by
    rw [schurMat, ← opMat_mul _ _ hPS, hsS, opMat_proj he]
  have hdet : (schurMat e R x).det ≠ 0 := (Matrix.isUnit_det_of_right_inverse hmat).ne_zero
  refine ⟨hdet, ?_⟩
  have hJ := hasDerivAt_log_det (f := schurMat e R) (f' := opMat e W)
    (fun i j => hasDerivAt_opMat_apply hs i j) hdet
  rw [Matrix.inv_eq_right_inv hmat, ← opMat_mul _ _ hPW,
    ← trace_eq_matrix_trace e (by rw [mul_assoc, hWP])] at hJ
  convert hJ using 1
  have hsplit := inv_mul_eq hP hNM hMN h1 h2 R'
  have hn1 : IsNuclear (G * R') := hR'.comp_left G
  have hn2 : IsNuclear ((1 - G * R x) * (S * (1 - R x * G) * R')) := by
    have := hR'.comp_left ((1 - G * R x) * (S * (1 - R x * G)))
    change IsNuclear ((1 - G * R x) * (S * (1 - R x * G)) * R') at this
    simpa only [mul_assoc] using this
  rw [hsplit, IsNuclear.trace_add hn1 hn2]
  have hA : IsNuclear (S * (1 - R x * G) * R') := hR'.comp_left _
  have hc := IsNuclear.trace_comp_comm hA (1 - G * R x)
  change trace ((S * (1 - R x * G) * R') * (1 - G * R x)) =
    trace ((1 - G * R x) * (S * (1 - R x * G) * R')) at hc
  rw [← hc]
  have : S * (1 - R x * G) * R' * (1 - G * R x) = S * W := by
    rw [hWdef]; simp only [mul_assoc]
  rw [this]
  rw [show perpInv e (R x) = G from rfl]
  ring

/-- **`Tr(R⁻¹R′) = Tr(R_⊥⁻¹R_⊥′) + (log det s)′`** for any finite orthonormal frame. -/
theorem trace_inv_mul_deriv_eq (he : Orthonormal ℝ e)
    (hR : HasDerivAt R R' x) (hR' : IsNuclear R') {Rinv : B →L[ℝ] B}
    (h1 : Rinv * R x = 1) (h2 : R x * Rinv = 1) (hM : IsUnit (bordered e (R x))) :
    trace (Rinv * R') = trace (perpInv e (R x) * R') +
      deriv (fun y => Real.log (schurMat e R y).det) x := by
  rw [(hasDerivAt_log_det_schurMat he hR hR' h1 h2 hM).2.deriv]
  ring

end Ops

end ArithCoh.Jorgenson.JoLu.ScalarFour
