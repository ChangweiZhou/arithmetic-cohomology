module

public import RequestProject.Jorgenson.Gluing.NuclearOperators
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.NoncommRing

/-!
# R3e split: the Schur / block trace identity in infinite dimensions

Let `B` be a real Hilbert space and `e : ι → B` an orthonormal family, `C = span e`
(finite-dimensional; for the scalar gate `ι = Fin 2`, the constants on the two cut circles),
`P = proj e = Σ |eᵢ⟩⟨eᵢ|`, `Q = 1 − P`. For a bounded operator `T`:

* `bordered e T = Q T Q + P`; it is a unit iff the compression `T_⊥ = Q T Q|_{C⊥}` is
  invertible, and `isUnit_bordered`: this holds whenever `T` is coercive
  (`C ‖φ‖² ≤ ⟪T φ, φ⟫`, e.g. the DtN operator `R(λ)`, `λ > 0`);
* `perpInv e T = (Q T Q + P)⁻¹ − P = T_⊥⁻¹ ⊕ 0` (`G`);
* `schurOp e T = P (T − T G T) P`, the Schur complement `s = T_CC − T_C⊥ T_⊥⁻¹ T_⊥C`,
  with matrix `schurMat e R λ = (⟪eᵢ, s(λ) eⱼ⟫)`.

Ring-theoretic core (`RingAlg`, `RingDeriv`; no analysis): `G R Q = Q`, `Q R G = Q`,
`G R G = G`, the **block inverse** `R⁻¹ = G + (1 − G R)(P R⁻¹ P)(1 − R G)` (`block_inv`),
`s · (P R⁻¹ P) = P` (`schur_mul_blockInv`) and `s′ = (1 − R G) R′ (1 − G R)` given
`G′ = −G R′ G` (`schur_deriv_eq`).

Main results:

* **`hasDerivAt_log_det_schurMat`**: for `R` differentiable at `x`, `R(x)` invertible,
  `R′(x)` nuclear, `R_⊥(x)` invertible, `e : Fin 2 → B` orthonormal:
  `det s(x) ≠ 0` and `(log det s)′(x) = Tr(R⁻¹R′) − Tr(G R′)`;
* **`trace_inv_mul_deriv_eq`**: `Tr(R⁻¹R′) = Tr(G R′) + (log det s)′`;
* `trace_perpInv_mul_eq_compress`: `Tr(G R′) = Tr(G · Q R′ Q)` (`= Tr(R_⊥⁻¹ R_⊥′)` on `C⊥`);
* `hasDerivAt_log_det_fin_two` (Jacobi, 2×2), `hasDerivAt_schurOp`.
-/

@[expose] public noncomputable section

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarSchurOp

open ArithCoh.Jorgenson.Gluing.Nuclear

section RingAlg

variable {A : Type*} [Ring A] {P R N Rinv : A}

theorem compl_mul_self (hP : P * P = P) : (1 - P) * P = 0 := by
  rw [sub_mul, one_mul, hP, sub_self]

theorem self_mul_compl (hP : P * P = P) : P * (1 - P) = 0 := by
  rw [mul_sub, mul_one, hP, sub_self]

theorem bordered_mul_proj (hP : P * P = P) : ((1 - P) * R * (1 - P) + P) * P = P := by
  rw [add_mul, hP, mul_assoc, compl_mul_self hP, mul_zero, zero_add]

theorem proj_mul_bordered (hP : P * P = P) : P * ((1 - P) * R * (1 - P) + P) = P := by
  rw [mul_add, hP, ← mul_assoc, ← mul_assoc, self_mul_compl hP, zero_mul, zero_mul, zero_add]

variable (hP : P * P = P) (hNM : N * ((1 - P) * R * (1 - P) + P) = 1)
  (hMN : ((1 - P) * R * (1 - P) + P) * N = 1)
include hP

theorem inv_mul_proj (hNM : N * ((1 - P) * R * (1 - P) + P) = 1) : N * P = P := by
  calc N * P = N * (((1 - P) * R * (1 - P) + P) * P) := by rw [bordered_mul_proj hP]
    _ = P := by rw [← mul_assoc, hNM, one_mul]

theorem proj_mul_inv (hMN : ((1 - P) * R * (1 - P) + P) * N = 1) : P * N = P := by
  calc P * N = (P * ((1 - P) * R * (1 - P) + P)) * N := by rw [proj_mul_bordered hP]
    _ = P := by rw [mul_assoc, hMN, mul_one]

include hNM hMN

theorem G_mul_proj : (N - P) * P = 0 := by rw [sub_mul, inv_mul_proj hP hNM, hP, sub_self]
theorem proj_mul_G : P * (N - P) = 0 := by rw [mul_sub, proj_mul_inv hP hMN, hP, sub_self]
theorem G_mul_compl : (N - P) * (1 - P) = N - P := by
  rw [mul_sub, mul_one, G_mul_proj hP hNM hMN, sub_zero]
theorem compl_mul_G : (1 - P) * (N - P) = N - P := by
  rw [sub_mul, one_mul, proj_mul_G hP hNM hMN, sub_zero]
theorem inv_mul_compl : N * (1 - P) = N - P := by rw [mul_sub, mul_one, inv_mul_proj hP hNM]
theorem compl_mul_inv : (1 - P) * N = N - P := by rw [sub_mul, one_mul, proj_mul_inv hP hMN]

/-- `G R Q = Q`. -/
theorem G_R_compl : (N - P) * R * (1 - P) = 1 - P := by
  have h := hNM
  rw [mul_add, inv_mul_proj hP hNM] at h
  have h2 := eq_sub_of_add_eq h
  calc (N - P) * R * (1 - P) = N * ((1 - P) * R * (1 - P)) := by
        rw [← inv_mul_compl hP hNM hMN]; simp only [mul_assoc]
    _ = 1 - P := h2

/-- `Q R G = Q`. -/
theorem compl_R_G : (1 - P) * R * (N - P) = 1 - P := by
  have h := hMN
  rw [add_mul, proj_mul_inv hP hMN] at h
  have h2 := eq_sub_of_add_eq h
  calc (1 - P) * R * (N - P) = (1 - P) * R * (1 - P) * N := by
        rw [← compl_mul_inv hP hNM hMN]; simp only [mul_assoc]
    _ = 1 - P := h2

theorem G_R_G : (N - P) * R * (N - P) = N - P := by
  calc (N - P) * R * (N - P) = (N - P) * R * ((1 - P) * (N - P)) := by
        rw [compl_mul_G hP hNM hMN]
    _ = ((N - P) * R * (1 - P)) * (N - P) := by simp only [mul_assoc]
    _ = N - P := by rw [G_R_compl hP hNM hMN, compl_mul_G hP hNM hMN]

/-- `(1 − G R) P = 1 − G R`. -/
theorem one_sub_GR_mul_proj : (1 - (N - P) * R) * P = 1 - (N - P) * R := by
  have h : (1 - (N - P) * R) * (1 - P) = 0 := by
    rw [sub_mul, one_mul, G_R_compl hP hNM hMN, sub_self]
  calc (1 - (N - P) * R) * P = (1 - (N - P) * R) - (1 - (N - P) * R) * (1 - P) := by
        rw [mul_sub, mul_one]; abel
    _ = _ := by rw [h, sub_zero]

/-- `P (1 − R G) = 1 − R G`. -/
theorem proj_mul_one_sub_RG : P * (1 - R * (N - P)) = 1 - R * (N - P) := by
  have h : (1 - P) * (1 - R * (N - P)) = 0 := by
    rw [mul_sub, mul_one, ← mul_assoc, compl_R_G hP hNM hMN, sub_self]
  calc P * (1 - R * (N - P)) = (1 - R * (N - P)) - (1 - P) * (1 - R * (N - P)) := by
        rw [sub_mul, one_mul]; abel
    _ = _ := by rw [h, sub_zero]

variable (hRR : Rinv * R = 1) (hRR' : R * Rinv = 1)
include hRR hRR'

/-- **Block inverse**: `R⁻¹ = G + (1 − G R) (P R⁻¹ P) (1 − R G)`. -/
theorem block_inv :
    Rinv = (N - P) + (1 - (N - P) * R) * (P * Rinv * P) * (1 - R * (N - P)) := by
  have e1 : (1 - (N - P) * R) * (P * Rinv * P) * (1 - R * (N - P)) =
      ((1 - (N - P) * R) * P) * Rinv * (P * (1 - R * (N - P))) := by
    simp only [mul_assoc]
  rw [e1, one_sub_GR_mul_proj hP hNM hMN, proj_mul_one_sub_RG hP hNM hMN]
  have e2 : (1 - (N - P) * R) * Rinv * (1 - R * (N - P)) =
      Rinv - (N - P) * (R * Rinv) - Rinv * R * (N - P) + (N - P) * R * (Rinv * R) * (N - P) := by
    noncomm_ring
  rw [e2, hRR, hRR', mul_one, one_mul, mul_one, G_R_G hP hNM hMN]
  abel

/-- `s · (P R⁻¹ P) = P`: the Schur complement is inverted on `C` by the `CC` block of `R⁻¹`. -/
theorem schur_mul_blockInv :
    (P * (R - R * (N - P) * R) * P) * (P * Rinv * P) = P := by
  have e1 : (P * (R - R * (N - P) * R) * P) * (P * Rinv * P) =
      P * R * ((1 - (N - P) * R) * P) * Rinv * P := by
    have : P * (R - R * (N - P) * R) * P * (P * Rinv * P) =
        P * R * (1 - (N - P) * R) * (P * P) * Rinv * P := by noncomm_ring
    rw [this, hP]; simp only [mul_assoc]
  rw [e1, one_sub_GR_mul_proj hP hNM hMN]
  have e2 : P * R * (1 - (N - P) * R) * Rinv * P =
      P * (R * Rinv) * P - P * R * (N - P) * (R * Rinv) * P := by noncomm_ring
  rw [e2, hRR', mul_one, mul_one, hP, mul_assoc (P * R), G_mul_proj hP hNM hMN, mul_zero,
    sub_zero]

/-- The trace split at the level of operators:
`R⁻¹ R′ = G R′ + (1 − G R) · ((P R⁻¹ P) (1 − R G) R′)`. -/
theorem inv_mul_eq (R' : A) :
    Rinv * R' = (N - P) * R' + (1 - (N - P) * R) * ((P * Rinv * P) * (1 - R * (N - P)) * R') := by
  conv_lhs => rw [block_inv hP hNM hMN hRR hRR']
  noncomm_ring

end RingAlg

section RingDeriv

variable {A : Type*} [Ring A] {P R N R' : A}
variable (hP : P * P = P) (hNM : N * ((1 - P) * R * (1 - P) + P) = 1)
  (hMN : ((1 - P) * R * (1 - P) + P) * N = 1)
include hP hNM hMN

/-- `−N (Q R′ Q) N = −G R′ G`. -/
theorem neg_inv_deriv : -(N * ((1 - P) * R' * (1 - P)) * N) = -((N - P) * R' * (N - P)) := by
  congr 1
  calc N * ((1 - P) * R' * (1 - P)) * N = (N * (1 - P)) * R' * ((1 - P) * N) := by
        simp only [mul_assoc]
    _ = _ := by rw [inv_mul_compl hP hNM hMN, compl_mul_inv hP hNM hMN]

/-- **`s′ = (1 − R G) R′ (1 − G R)`** with `G′ = −G R′ G`. -/
theorem schur_deriv_eq :
    P * (R' - (R' * (N - P) * R + R * (-((N - P) * R' * (N - P))) * R + R * (N - P) * R')) * P
      = (1 - R * (N - P)) * R' * (1 - (N - P) * R) := by
  have e : R' - (R' * (N - P) * R + R * (-((N - P) * R' * (N - P))) * R + R * (N - P) * R') =
      (1 - R * (N - P)) * R' * (1 - (N - P) * R) := by noncomm_ring
  rw [e]
  calc P * ((1 - R * (N - P)) * R' * (1 - (N - P) * R)) * P
      = (P * (1 - R * (N - P))) * R' * ((1 - (N - P) * R) * P) := by simp only [mul_assoc]
    _ = _ := by rw [proj_mul_one_sub_RG hP hNM hMN, one_sub_GR_mul_proj hP hNM hMN]

end RingDeriv

/-! ### The projection onto `C` and `CC` matrices -/

section Ops

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  {ι : Type*} [Fintype ι] (e : ι → B)

/-- The orthogonal projection `P = Σ |eᵢ⟩⟨eᵢ|` onto `C = span e` (for `e` orthonormal). -/
def proj : B →L[ℝ] B := finiteSum e e

theorem proj_apply (v : B) : proj e v = ∑ i, inner ℝ (e i) v • e i := finiteSum_apply e e v

/-- The matrix `⟪eᵢ, T eⱼ⟫` of the `CC` block of `T`. -/
def opMat (T : B →L[ℝ] B) : Matrix ι ι ℝ := Matrix.of fun i j => inner ℝ (e i) (T (e j))

theorem mul_proj_eq_finiteSum (T : B →L[ℝ] B) :
    T * proj e = finiteSum (fun i => T (e i)) e := by
  ext v
  rw [ContinuousLinearMap.mul_apply, proj_apply, finiteSum_apply, map_sum]
  simp [map_smul]

theorem trace_eq_matrix_trace {T : B →L[ℝ] B} (hT : T * proj e = T) :
    trace T = Matrix.trace (opMat e T) := by
  conv_lhs => rw [← hT, mul_proj_eq_finiteSum, trace_finiteSum]
  rfl

theorem opMat_mul (T : B →L[ℝ] B) {U : B →L[ℝ] B} (hU : proj e * U = U) :
    opMat e (T * U) = opMat e T * opMat e U := by
  ext i j
  simp only [opMat, Matrix.of_apply, Matrix.mul_apply, ContinuousLinearMap.mul_apply]
  conv_lhs => rw [← hU, ContinuousLinearMap.mul_apply, proj_apply, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, inner_smul_right, mul_comm]

variable {e}

theorem inner_e_proj (he : Orthonormal ℝ e) (i : ι) (v : B) :
    inner ℝ (e i) (proj e v) = inner ℝ (e i) v := by
  classical
  rw [proj_apply, inner_sum]
  simp only [inner_smul_right, orthonormal_iff_ite.mp he, mul_ite, mul_one, mul_zero]
  simp

theorem proj_e (he : Orthonormal ℝ e) (j : ι) : proj e (e j) = e j := by
  classical
  rw [proj_apply]
  simp only [orthonormal_iff_ite.mp he]
  simp

theorem proj_mul_proj (he : Orthonormal ℝ e) : proj e * proj e = proj e := by
  ext v
  rw [ContinuousLinearMap.mul_apply]
  conv_lhs => rw [proj_apply]
  simp only [inner_e_proj he]
  rw [proj_apply]

theorem opMat_proj [DecidableEq ι] (he : Orthonormal ℝ e) : opMat e (proj e) = 1 := by
  ext i j
  simp only [opMat, Matrix.of_apply, proj_e he, orthonormal_iff_ite.mp he, Matrix.one_apply]

theorem inner_proj_left (u v : B) :
    inner ℝ (proj e u) v = ∑ i, inner ℝ (e i) u * inner ℝ (e i) v := by
  rw [proj_apply, sum_inner]
  simp only [inner_smul_left, RCLike.conj_to_real]

theorem inner_proj_comm (u v : B) : inner ℝ (proj e u) v = inner ℝ u (proj e v) := by
  rw [inner_proj_left, real_inner_comm, inner_proj_left]
  simp only [mul_comm]

theorem inner_proj_self_nonneg (u : B) : 0 ≤ inner ℝ (proj e u) u := by
  rw [inner_proj_left]
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem inner_proj_self_eq (he : Orthonormal ℝ e) (u : B) :
    inner ℝ (proj e u) u = ‖proj e u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_proj_comm u (proj e u),
    ← ContinuousLinearMap.mul_apply, proj_mul_proj he]
  exact inner_proj_comm u u

/-! ### The bordered operator and the inverse of the compression -/

variable (e)

/-- The bordered operator `M = Q T Q + P` (`Q = 1 − P`). It is invertible iff the compression
`T_⊥ = Q T Q|_{C⊥}` is, with `M⁻¹ = T_⊥⁻¹ ⊕ 1_C`. -/
def bordered (T : B →L[ℝ] B) : B →L[ℝ] B := (1 - proj e) * T * (1 - proj e) + proj e

/-- `G = T_⊥⁻¹ ⊕ 0`: the inverse of the compression of `T` to `C⊥`, extended by `0` on `C`. -/
def perpInv (T : B →L[ℝ] B) : B →L[ℝ] B := Ring.inverse (bordered e T) - proj e

/-- The Schur complement `s = T_CC − T_C⊥ T_⊥⁻¹ T_⊥C = P (T − T G T) P`, as an operator on `B`. -/
def schurOp (T : B →L[ℝ] B) : B →L[ℝ] B := proj e * (T - T * perpInv e T * T) * proj e

/-- The matrix of the Schur complement of `R(y)` in the frame `e`. -/
def schurMat (R : ℝ → B →L[ℝ] B) (y : ℝ) : Matrix ι ι ℝ := opMat e (schurOp e (R y))

variable {e}

/-- An operator bounded below (`C ‖φ‖² ≤ ⟪T φ, φ⟫`) is invertible (Lax–Milgram). -/
theorem isUnit_of_lower_bound {T : B →L[ℝ] B} {C : ℝ} (hC : 0 < C)
    (h : ∀ φ, C * ‖φ‖ ^ 2 ≤ inner ℝ (T φ) φ) : IsUnit T := by
  have hco : IsCoercive ((innerSL ℝ).comp T) :=
    ⟨C, hC, fun u => by simpa [sq, mul_assoc] using h u⟩
  set E := hco.continuousLinearEquivOfBilin
  have hE : ∀ u, E u = T u := fun u => by
    refine ext_inner_right ℝ fun v => ?_
    rw [hco.continuousLinearEquivOfBilin_apply]
    rfl
  refine ⟨⟨T, (E.symm : B →L[ℝ] B), ?_, ?_⟩, rfl⟩
  · ext v
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply]
    rw [← hE]
    exact E.apply_symm_apply v
  · ext v
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.one_apply]
    rw [← hE]
    exact E.symm_apply_apply v

/-- **The compression of a coercive operator is invertible**: if `C ‖φ‖² ≤ ⟪T φ, φ⟫`, the
bordered operator `Q T Q + P` is a unit. -/
theorem isUnit_bordered (he : Orthonormal ℝ e) {T : B →L[ℝ] B} {C : ℝ} (hC : 0 < C)
    (h : ∀ φ, C * ‖φ‖ ^ 2 ≤ inner ℝ (T φ) φ) : IsUnit (bordered e T) := by
  refine isUnit_of_lower_bound (C := min C 1 / 2) (by positivity) fun u => ?_
  set w := u - proj e u with hw
  have hQ : ∀ x, ((1 - proj e) x) = x - proj e x := fun x => by
    simp [ContinuousLinearMap.sub_apply]
  have hsa : ∀ x, inner ℝ ((1 - proj e) x) u = inner ℝ x w := fun x => by
    rw [hQ, inner_sub_left, inner_proj_comm, hw, inner_sub_right]
  have e1 : inner ℝ (bordered e T u) u = inner ℝ (T w) w + ‖proj e u‖ ^ 2 := by
    simp only [bordered, ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply]
    rw [inner_add_left, hsa, inner_proj_self_eq he, hQ]
  have hu : ‖u‖ ≤ ‖proj e u‖ + ‖w‖ := by
    have : u = proj e u + w := by rw [hw]; abel
    calc ‖u‖ = ‖proj e u + w‖ := by rw [← this]
      _ ≤ _ := norm_add_le _ _
  have hTw := h w
  have hm1 : min C 1 ≤ C := min_le_left _ _
  have hm2 : min C 1 ≤ 1 := min_le_right _ _
  have hm0 : 0 < min C 1 := lt_min hC one_pos
  set a := ‖proj e u‖
  set b := ‖w‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have h2 : ‖u‖ ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    have := pow_le_pow_left₀ (norm_nonneg u) hu 2
    nlinarith [sq_nonneg (a - b)]
  rw [e1]
  have h3 : min C 1 * (a ^ 2 + b ^ 2) ≤ C * b ^ 2 + a ^ 2 := by
    nlinarith [sq_nonneg a, sq_nonneg b]
  have h4 : min C 1 / 2 * ‖u‖ ^ 2 ≤ min C 1 * (a ^ 2 + b ^ 2) := by
    have := mul_le_mul_of_nonneg_left h2 (le_of_lt (half_pos hm0))
    linarith
  linarith

/-! ### Derivatives -/

/-- Entries of the `CC` block are differentiable along a differentiable operator family. -/
theorem hasDerivAt_opMat_apply {T : ℝ → B →L[ℝ] B} {T' : B →L[ℝ] B} {x : ℝ}
    (hT : HasDerivAt T T' x) (i j : ι) :
    HasDerivAt (fun y => opMat e (T y) i j) (opMat e T' i j) x := by
  let L : (B →L[ℝ] B) →L[ℝ] ℝ := (innerSL ℝ (e i)).comp (ContinuousLinearMap.apply ℝ B (e j))
  have h := L.hasFDerivAt.comp_hasDerivAt x hT
  simpa [L, opMat] using h

/-- **Jacobi's formula for 2×2 matrices**: `(log det f)′ = Tr(f⁻¹ f′)`. -/
theorem hasDerivAt_log_det_fin_two {f : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {f' : Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ}
    (hf : ∀ i j, HasDerivAt (fun y => f y i j) (f' i j) x) (hd : (f x).det ≠ 0) :
    HasDerivAt (fun y => Real.log (f y).det) (Matrix.trace ((f x)⁻¹ * f')) x := by
  have hdet : HasDerivAt (fun y => (f y).det)
      (f' 0 0 * f x 1 1 + f x 0 0 * f' 1 1 - (f' 0 1 * f x 1 0 + f x 0 1 * f' 1 0)) x := by
    simp_rw [Matrix.det_fin_two]
    exact ((hf 0 0).fun_mul (hf 1 1)).sub ((hf 0 1).fun_mul (hf 1 0))
  convert hdet.log hd using 1
  rw [Matrix.det_fin_two] at hd ⊢
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two]
  simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, smul_eq_mul, Ring.inverse_eq_inv']
  field_simp
  ring

variable {R : ℝ → B →L[ℝ] B} {R' : B →L[ℝ] B} {x : ℝ}

/-- **Derivative of the Schur complement**: `s′ = (1 − R G) R′ (1 − G R)` (with `G′ = −G R′ G`). -/
theorem hasDerivAt_schurOp (he : Orthonormal ℝ e) (hR : HasDerivAt R R' x)
    (hM : IsUnit (bordered e (R x))) :
    HasDerivAt (fun y => schurOp e (R y))
      ((1 - R x * perpInv e (R x)) * R' * (1 - perpInv e (R x) * R x)) x := by
  have hP := proj_mul_proj he
  set P := proj e
  set N := Ring.inverse (bordered e (R x)) with hN
  have hNM : N * ((1 - P) * R x * (1 - P) + P) = 1 := Ring.inverse_mul_cancel _ hM
  have hMN : ((1 - P) * R x * (1 - P) + P) * N = 1 := Ring.mul_inverse_cancel _ hM
  have hB : HasDerivAt (fun y => bordered e (R y)) ((1 - P) * R' * (1 - P)) x :=
    ((hR.const_mul (1 - P)).mul_const (1 - P)).add_const P
  have hInv : HasDerivAt (fun y => Ring.inverse (bordered e (R y)))
      (-(N * ((1 - P) * R' * (1 - P)) * N)) x := by
    have h := (hasFDerivAt_ringInverse (𝕜 := ℝ) hM.unit).comp_hasDerivAt_of_eq x hB
      hM.unit_spec.symm
    rw [← Ring.inverse_unit, hM.unit_spec] at h
    simpa [ContinuousLinearMap.mulLeftRight_apply] using h
  have hG : HasDerivAt (fun y => perpInv e (R y)) (-((N - P) * R' * (N - P))) x := by
    rw [← neg_inv_deriv hP hNM hMN]
    exact hInv.sub_const P
  have hs := (((hR.sub ((hR.fun_mul hG).fun_mul hR)).const_mul P).mul_const P)
  convert hs using 1
  have hG' : perpInv e (R x) = N - P := rfl
  rw [hG', ← schur_deriv_eq hP hNM hMN]
  noncomm_ring

/-! ### The Schur trace identity -/

/-- `Tr(G R′) = Tr(G · Q R′ Q)`: the `C⊥` part is the trace of `R_⊥⁻¹ R_⊥′` on `C⊥`. -/
theorem trace_perpInv_mul_eq_compress (he : Orthonormal ℝ e) {T : B →L[ℝ] B}
    (hT : IsUnit (bordered e T)) {R' : B →L[ℝ] B} (hR' : IsNuclear R') :
    trace (perpInv e T * R') =
      trace (perpInv e T * ((1 - proj e) * R' * (1 - proj e))) := by
  have hP := proj_mul_proj he
  have hNM := Ring.inverse_mul_cancel _ hT
  have hMN := Ring.mul_inverse_cancel _ hT
  set P := proj e
  set N := Ring.inverse (bordered e T)
  have hGQ : (N - P) * (1 - P) = N - P := G_mul_compl hP hNM hMN
  have hQG : (1 - P) * (N - P) = N - P := compl_mul_G hP hNM hMN
  have hA : IsNuclear ((N - P) * (1 - P) * R') := hR'.comp_left _
  have h := IsNuclear.trace_comp_comm hA (1 - P)
  show trace ((N - P) * R') = trace ((N - P) * ((1 - P) * R' * (1 - P)))
  have e1 : (N - P) * ((1 - P) * R' * (1 - P)) = (N - P) * (1 - P) * R' * (1 - P) := by
    simp only [mul_assoc]
  rw [e1]
  change trace (((N - P) * (1 - P) * R').comp (1 - P)) = _ at h
  rw [show (N - P) * (1 - P) * R' * (1 - P) = ((N - P) * (1 - P) * R').comp (1 - P) from rfl, h]
  change _ = trace ((1 - P) * ((N - P) * (1 - P) * R'))
  rw [hGQ, ← mul_assoc, hQG]

/-- **The infinite-dimensional Schur trace identity.** Let `R(λ)` be a differentiable family of
bounded operators on `B = C ⊕ C⊥` (`C = span e`, `e` orthonormal, `dim C = 2`) with `R(x)`
invertible (`R⁻¹ = Rinv`), `R′(x)` nuclear, and the compression `R_⊥(x)` invertible. Then
the Schur complement `s(λ)` has `det s(x) ≠ 0` and
`(log det s)′(x) = Tr(R⁻¹ R′) − Tr(R_⊥⁻¹ R_⊥′)` (with `R_⊥⁻¹ R_⊥′` realized as `G R′`,
`G = perpInv e (R x)`). -/
theorem hasDerivAt_log_det_schurMat {e : Fin 2 → B} (he : Orthonormal ℝ e)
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
  have hJ := hasDerivAt_log_det_fin_two (f := schurMat e R) (f' := opMat e W)
    (fun i j => hasDerivAt_opMat_apply hs i j) hdet
  rw [Matrix.inv_eq_right_inv hmat, ← opMat_mul _ _ hPW,
    ← trace_eq_matrix_trace e (by rw [mul_assoc, hWP])] at hJ
  convert hJ using 1
  -- `Tr(R⁻¹R′) = Tr(G R′) + Tr(S W)`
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

/-- **`Tr(R⁻¹R′) = Tr(R_⊥⁻¹R_⊥′) + (log det s)′`** (the R3e block split, `deriv` form). -/
theorem trace_inv_mul_deriv_eq {e : Fin 2 → B} (he : Orthonormal ℝ e)
    (hR : HasDerivAt R R' x) (hR' : IsNuclear R') {Rinv : B →L[ℝ] B}
    (h1 : Rinv * R x = 1) (h2 : R x * Rinv = 1) (hM : IsUnit (bordered e (R x))) :
    trace (Rinv * R') = trace (perpInv e (R x) * R') +
      deriv (fun y => Real.log (schurMat e R y).det) x := by
  rw [(hasDerivAt_log_det_schurMat he hR hR' h1 h2 hM).2.deriv]
  ring

end Ops

end ArithCoh.Jorgenson.JoLu.ScalarSchurOp
