module

public import RequestProject.Jorgenson.JoLu.ScalarFourGate
public import RequestProject.Jorgenson.JoLu.ScalarCmpGap
public import RequestProject.Jorgenson.Gluing.ConvergenceBoundsDtN

/-!
# R3e, 4-mode constant block, large `λ`: comparison of Schur determinants

For two closed forms `F_f`, `F_c` on the same trace space `B`, a finite orthonormal frame `e`,
and a unitary `U` with `U (proj e) U⁻¹ = proj e`, write `E(λ) = R_f(λ) − U R_c(λ) U⁻¹`. Then

  `log det s_f(λ) − log det s_c(λ) = − log det (1 + S_c(λ) H(λ))`,

with `S_c = schurMat (U⁻¹ ∘ e) R_c` (the inverse of the Neumann-to-Dirichlet matrix
`N_c = ⟪U⁻¹eᵢ, R_c⁻¹ U⁻¹eⱼ⟫`) and `H = ⟪eᵢ, (R_f⁻¹ − U R_c⁻¹ U⁻¹) eⱼ⟫`
(`log_frameSchurDet_sub_eq`). All the other factors are polynomially bounded for `λ ≥ 1`:

* `‖R(λ)⁻¹‖ ≤ (‖γ‖² + 1)/c` (closedness; `Krein.ClosedForm.norm_dtnInv_le_of_closed`);
* `‖R(λ)‖ ≤ 2 ((‖q‖ + λ ‖ι‖²) ‖W‖² + 1)` (Dirichlet principle against a fixed bounded right
  inverse `W` of `γ`, and polarization; `norm_R_le`);
* `‖perpInv‖ ≤ perpK c` from coercivity of `R_c` on `C⊥` (`ScalarCmp.norm_perpInv_le_of_perp_coercive`).

Hence (**`tendsto_log_frameSchurDet_sub`**) `λ² ‖E(λ)‖ → 0` implies
`log det s_f(λ) − log det s_c(λ) → 0` as `λ → ∞`: the constant-mode Schur determinants of the
two forms have the same large-`λ` asymptotics as soon as their DtN maps agree (up to the
unitary) to order `o(λ⁻²)`.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped RealInnerProductSpace

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarInf

open ArithCoh.Jorgenson.Gluing.Krein ArithCoh.Jorgenson.JoLu.ScalarSchurOp
open ArithCoh.Jorgenson.Gluing.Convergence
open ArithCoh.Jorgenson.JoLu.ScalarFour

section Mat

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem opMat_add (e : ι → B) (S T : B →L[ℝ] B) : opMat e (S + T) = opMat e S + opMat e T := by
  ext i j; simp [opMat, inner_add_right]

theorem abs_opMat_le {e : ι → B} (he : Orthonormal ℝ e) (T : B →L[ℝ] B) (i j : ι) :
    |opMat e T i j| ≤ ‖T‖ := by
  simp only [opMat, Matrix.of_apply]
  calc |⟪e i, T (e j)⟫| ≤ ‖e i‖ * ‖T (e j)‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * (‖T‖ * 1) := by
        rw [he.1 i]
        gcongr
        simpa [he.1 j] using T.le_opNorm (e j)
    _ = ‖T‖ := by ring

theorem opMat_conjL (U : B ≃ₗᵢ[ℝ] B) (e : ι → B) (T : B →L[ℝ] B) :
    opMat e (conjL U T) = opMat (fun i => U.symm (e i)) T := by
  ext i j
  simp only [opMat, Matrix.of_apply, conjL, ContinuousLinearMap.comp_apply]
  show ⟪e i, U (T (U.symm (e j)))⟫ = _
  rw [← U.inner_map_map (U.symm (e i)) (T (U.symm (e j))), U.apply_symm_apply]

theorem opMat_one {e : ι → B} (he : Orthonormal ℝ e) : opMat e 1 = 1 := by
  ext i j
  simp only [opMat, Matrix.of_apply, ContinuousLinearMap.one_apply, orthonormal_iff_ite.mp he,
    Matrix.one_apply]

/-- The change-of-frame matrix `O k j = ⟪e k, e' j⟫`. -/
def frameChange (e e' : ι → B) : Matrix ι ι ℝ := Matrix.of fun k j => ⟪e k, e' j⟫

theorem expand_of_proj_eq {e e' : ι → B} (he' : Orthonormal ℝ e') (h : proj e = proj e')
    (j : ι) : e' j = ∑ k, frameChange e e' k j • e k := by
  conv_lhs => rw [← proj_e he' j, ← h, proj_apply]
  rfl

theorem opMat_change {e e' : ι → B} (he' : Orthonormal ℝ e') (h : proj e = proj e')
    (T : B →L[ℝ] B) :
    opMat e' T = (frameChange e e').transpose * opMat e T * frameChange e e' := by
  ext i j
  have hx := expand_of_proj_eq he' h
  set O := frameChange e e'
  have : opMat e' T i j = ⟪∑ k, O k i • e k, T (∑ l, O l j • e l)⟫ := by
    rw [← hx i, ← hx j]; rfl
  rw [this]
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, Matrix.mul_apply, Matrix.transpose_apply, opMat, Matrix.of_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring

/-- The determinant of a compressed operator only depends on the projection of the frame. -/
theorem det_opMat_eq_of_proj_eq {e e' : ι → B} (he : Orthonormal ℝ e) (he' : Orthonormal ℝ e')
    (h : proj e = proj e') (T : B →L[ℝ] B) : (opMat e' T).det = (opMat e T).det := by
  have h1 := opMat_change he' h T
  have h2 := opMat_change he' h 1
  rw [opMat_one he, opMat_one he', Matrix.mul_one] at h2
  have h3 := congrArg Matrix.det h2
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h3
  rw [h1, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  linear_combination (-(opMat e T).det) * h3

theorem proj_symm_of_conjL (U : B ≃ₗᵢ[ℝ] B) {e : ι → B} (hU : conjL U (proj e) = proj e) :
    proj (fun i => U.symm (e i)) = proj e := by
  have h := ScalarPerp.conjL_proj U (ef := e) (ec := fun i => U.symm (e i)) (fun i => by simp)
  rw [← hU] at h
  ext v
  have := congrArg (fun T => T (U v)) h
  simp only [conjL, ContinuousLinearMap.comp_apply] at this
  have e1 : (uLinv U) (U v) = v := by show U.symm (U v) = v; simp
  rw [e1] at this
  exact U.injective this

theorem norm_schurOp_le {e : ι → B} (he : Orthonormal ℝ e) (T : B →L[ℝ] B) :
    ‖schurOp e T‖ ≤ ‖T‖ + ‖T‖ ^ 2 * ‖perpInv e T‖ := by
  have hP := ScalarCmp.norm_proj_le he
  unfold schurOp
  calc ‖proj e * (T - T * perpInv e T * T) * proj e‖
      ≤ ‖proj e‖ * ‖T - T * perpInv e T * T‖ * ‖proj e‖ := by
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ ≤ 1 * (‖T‖ + ‖T‖ * ‖perpInv e T‖ * ‖T‖) * 1 := by
        gcongr
        refine (norm_sub_le _ _).trans ?_
        gcongr
        refine (norm_mul_le _ _).trans ?_
        gcongr
        exact norm_mul_le _ _
    _ = ‖T‖ + ‖T‖ ^ 2 * ‖perpInv e T‖ := by ring

/-- **Polarization**: a symmetric nonnegative operator with `⟪T x, x⟫ ≤ C ‖x‖²` (`C > 0`) has
`‖T‖ ≤ 2 C`. -/
theorem norm_le_of_inner_le {T : B →L[ℝ] B} {C : ℝ} (hC : 0 < C)
    (hsymm : ∀ x y, ⟪T x, y⟫ = ⟪T y, x⟫) (hpos : ∀ x, 0 ≤ ⟪T x, x⟫)
    (hle : ∀ x, ⟪T x, x⟫ ≤ C * ‖x‖ ^ 2) : ‖T‖ ≤ 2 * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  set s : ℝ := (2 * C)⁻¹ with hs
  have hs0 : 0 < s := by positivity
  have hCs : C * s = 1 / 2 := by rw [hs]; field_simp
  have hsC : s * (2 * C) = 1 := by rw [hs]; field_simp
  clear_value s
  set y := s • T x
  have hpol : 4 * ⟪T x, y⟫ = ⟪T (x + y), x + y⟫ - ⟪T (x - y), x - y⟫ := by
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right]
    rw [hsymm y x]; ring
  have h1 := hle (x + y)
  have h2 := hpos (x - y)
  have hpar : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    have := norm_add_sq_real x y
    have := norm_sub_sq_real x y
    nlinarith [sq_nonneg ‖x - y‖]
  have hy : ⟪T x, y⟫ = s * ‖T x‖ ^ 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
  have hyn : ‖y‖ ^ 2 = s ^ 2 * ‖T x‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs0]; ring
  have key : 4 * (s * ‖T x‖ ^ 2) ≤ C * (2 * ‖x‖ ^ 2 + 2 * (s ^ 2 * ‖T x‖ ^ 2)) := by
    rw [← hy, ← hyn, hpol]
    nlinarith
  have key2 : 3 * ‖T x‖ ^ 2 ≤ 4 * C ^ 2 * ‖x‖ ^ 2 := by
    have : 4 * (s * ‖T x‖ ^ 2) * (2 * C) ≤
        C * (2 * ‖x‖ ^ 2 + 2 * (s ^ 2 * ‖T x‖ ^ 2)) * (2 * C) :=
      mul_le_mul_of_nonneg_right key (by positivity)
    have e1 : 4 * (s * ‖T x‖ ^ 2) * (2 * C) = 4 * ‖T x‖ ^ 2 := by
      linear_combination (4 * ‖T x‖ ^ 2) * hsC
    have e2 : C * (2 * ‖x‖ ^ 2 + 2 * (s ^ 2 * ‖T x‖ ^ 2)) * (2 * C) =
        4 * C ^ 2 * ‖x‖ ^ 2 + ‖T x‖ ^ 2 := by
      linear_combination (4 * (C * s + 1 / 2) * ‖T x‖ ^ 2) * hCs
    linarith
  have hsq : ‖T x‖ ^ 2 ≤ (2 * C * ‖x‖) ^ 2 := by nlinarith [sq_nonneg ‖x‖, sq_nonneg C]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 hsq

end Mat

section Form

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  {V H V' H' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [CompleteSpace V']
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A fixed bounded right inverse `W` of the trace map `γ`. -/
def rInv (F : ClosedForm V B H) : B →L[ℝ] V := (F.toFormData 1 one_pos).rightInv

theorem γ_rInv (F : ClosedForm V B H) (φ : B) : F.γ (rInv F φ) = φ :=
  (F.toFormData 1 one_pos).γ_rightInv φ

/-- `(‖q‖ + λ ‖ι‖²) ‖W‖²`. -/
def rConst (F : ClosedForm V B H) (t : ℝ) : ℝ := (‖F.q‖ + t * ‖F.ι‖ ^ 2) * ‖rInv F‖ ^ 2

theorem rConst_nonneg (F : ClosedForm V B H) {t : ℝ} (ht : 0 ≤ t) : 0 ≤ rConst F t := by
  unfold rConst; positivity

/-- **Dirichlet upper bound** `⟪R(λ) φ, φ⟫ ≤ (‖q‖ + λ ‖ι‖²) ‖W‖² ‖φ‖²`. -/
theorem inner_R_le_rConst (F : ClosedForm V B H) {t : ℝ} (ht : 0 < t) (φ : B) :
    ⟪F.R t φ, φ⟫ ≤ rConst F t * ‖φ‖ ^ 2 := by
  have h1 : ⟪F.R t φ, φ⟫ ≤ F.qt t (rInv F φ) (rInv F φ) := by
    rw [F.R_of_pos ht]
    exact ArithCoh.Jorgenson.Gluing.CollarDtN.inner_dtn_le (F.toFormData t ht) φ (γ_rInv F φ)
  refine h1.trans ?_
  rw [F.qt_apply, real_inner_self_eq_norm_sq]
  set w := rInv F φ
  have hq : F.q w w ≤ ‖F.q‖ * ‖w‖ ^ 2 := by
    have := F.q.le_opNorm₂ w w
    rw [Real.norm_eq_abs] at this
    nlinarith [le_abs_self (F.q w w)]
  have hι : ‖F.ι w‖ ^ 2 ≤ ‖F.ι‖ ^ 2 * ‖w‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (F.ι.le_opNorm w) 2
  have hw : ‖w‖ ^ 2 ≤ ‖rInv F‖ ^ 2 * ‖φ‖ ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ((rInv F).le_opNorm φ) 2
  have hA : 0 ≤ ‖F.q‖ + t * ‖F.ι‖ ^ 2 := by positivity
  calc F.q w w + t * ‖F.ι w‖ ^ 2 ≤ ‖F.q‖ * ‖w‖ ^ 2 + t * (‖F.ι‖ ^ 2 * ‖w‖ ^ 2) := by
        gcongr
    _ = (‖F.q‖ + t * ‖F.ι‖ ^ 2) * ‖w‖ ^ 2 := by ring
    _ ≤ (‖F.q‖ + t * ‖F.ι‖ ^ 2) * (‖rInv F‖ ^ 2 * ‖φ‖ ^ 2) := by gcongr
    _ = rConst F t * ‖φ‖ ^ 2 := by unfold rConst; ring

theorem R_symm (F : ClosedForm V B H) {t : ℝ} (ht : 0 < t) (x y : B) :
    ⟪F.R t x, y⟫ = ⟪F.R t y, x⟫ := by
  rw [F.inner_R ht, F.inner_R ht, F.qt_apply, F.qt_apply, F.symm, real_inner_comm (F.ι _)]

theorem R_nonneg (F : ClosedForm V B H) {t : ℝ} (ht : 0 < t) (x : B) : 0 ≤ ⟪F.R t x, x⟫ := by
  rw [F.inner_R ht, F.qt_apply]
  have := F.nonneg (F.E t x)
  have := real_inner_self_nonneg (x := F.ι (F.E t x))
  positivity

/-- **`‖R(λ)‖ ≤ 2 ((‖q‖ + λ ‖ι‖²) ‖W‖² + 1)`.** -/
theorem norm_R_le (F : ClosedForm V B H) {t : ℝ} (ht : 0 < t) :
    ‖F.R t‖ ≤ 2 * (rConst F t + 1) := by
  have hC : 0 < rConst F t + 1 := by linarith [rConst_nonneg F ht.le]
  refine norm_le_of_inner_le hC (R_symm F ht) (R_nonneg F ht) fun x => ?_
  have := inner_R_le_rConst F ht x
  nlinarith [sq_nonneg ‖x‖]

/-- `‖R(λ)‖ ≤ Cᵣ λ` for `λ ≥ 1`, `Cᵣ = 2 (rConst 1 + 1)`. -/
theorem norm_R_le_mul (F : ClosedForm V B H) {t : ℝ} (ht : 1 ≤ t) :
    ‖F.R t‖ ≤ 2 * (rConst F 1 + 1) * t := by
  refine (norm_R_le F (one_pos.trans_le ht)).trans ?_
  have h1 : rConst F t ≤ rConst F 1 * t := by
    unfold rConst
    have := norm_nonneg F.q
    have : 0 ≤ ‖rInv F‖ ^ 2 := by positivity
    have : 0 ≤ ‖F.ι‖ ^ 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left ht (norm_nonneg F.q)]
  have h0 := rConst_nonneg F zero_le_one
  nlinarith

/-- `‖R(λ)⁻¹‖ ≤ (‖γ‖² + 1)/c` for `λ ≥ 1`. -/
theorem norm_dtnInv_le_of_one_le (F : ClosedForm V B H) {t : ℝ} (ht : 1 ≤ t) :
    ‖(F.toFormData t (one_pos.trans_le ht)).dtnInv‖ ≤ (‖F.γ‖ ^ 2 + 1) / F.cst := by
  have h := F.norm_dtnInv_le_of_closed F.cst_pos F.closed_bound (one_pos.trans_le ht)
  rwa [min_eq_left ht, one_mul] at h

/-- `R_f⁻¹ − U R_c⁻¹ U⁻¹ = −R_f⁻¹ (R_f − U R_c U⁻¹) U R_c⁻¹ U⁻¹`. -/
theorem dtnInv_sub_conjL_eq (Ff : ClosedForm V B H) (Fc : ClosedForm V' B H')
    (U : B ≃ₗᵢ[ℝ] B) {t : ℝ} (ht : 0 < t) :
    (Ff.toFormData t ht).dtnInv - conjL U (Fc.toFormData t ht).dtnInv =
      -((Ff.toFormData t ht).dtnInv * (Ff.R t - conjL U (Fc.R t)) *
        conjL U (Fc.toFormData t ht).dtnInv) := by
  ext φ
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply, conjL, ContinuousLinearMap.comp_apply]
  have h1 : ∀ x, (Ff.toFormData t ht).dtnInv (Ff.R t x) = x := fun x => by
    rw [Ff.R_of_pos ht]; exact (Ff.toFormData t ht).dtnInv_dtn x
  have h2 : ∀ x, Fc.R t ((Fc.toFormData t ht).dtnInv x) = x := fun x => Fc.R_dtnInv ht x
  have h3 : ∀ x, uLinv U (uL U x) = x := fun x => by simp
  have h4 : ∀ x, uL U (uLinv U x) = x := fun x => by simp
  rw [h3, h2, h4, map_sub, h1]
  abel

/-- **The determinant identity**: `log det s_f − log det s_c = − log det (1 + S_c H)`. -/
theorem log_frameSchurDet_sub_eq (Ff : ClosedForm V B H) (Fc : ClosedForm V' B H')
    {e : ι → B} (he : Orthonormal ℝ e) (U : B ≃ₗᵢ[ℝ] B) (hU : conjL U (proj e) = proj e)
    {t : ℝ} (ht : 0 < t) :
    Real.log (frameSchurDet Ff e t) - Real.log (frameSchurDet Fc e t) =
      -Real.log (1 + schurMat (fun i => U.symm (e i)) Fc.R t *
        opMat e ((Ff.toFormData t ht).dtnInv - conjL U (Fc.toFormData t ht).dtnInv)).det := by
  set e' : ι → B := fun i => U.symm (e i)
  have he' : Orthonormal ℝ e' := he.comp_linearIsometryEquiv U.symm
  have hp : proj e' = proj e := proj_symm_of_conjL U hU
  have hdet : (ntdMat4 Fc e' ht).det = (ntdMat4 Fc e ht).det :=
    det_opMat_eq_of_proj_eq he he' hp.symm _
  have mf := frameSchurDet_mul_det_ntdMat4 Ff he ht
  have mc := frameSchurDet_mul_det_ntdMat4 Fc he ht
  set S := schurMat e' Fc.R t
  have hS : S * ntdMat4 Fc e' ht = 1 := schurMat_mul_ntdMat4 Fc he' ht
  have hS' : ntdMat4 Fc e' ht * S = 1 := mul_eq_one_comm.1 hS
  set Hm := opMat e ((Ff.toFormData t ht).dtnInv - conjL U (Fc.toFormData t ht).dtnInv)
  have hN : ntdMat4 Ff e ht = ntdMat4 Fc e' ht * (1 + S * Hm) := by
    rw [mul_add, mul_one, ← mul_assoc, hS', one_mul]
    have : ntdMat4 Fc e' ht = opMat e (conjL U (Fc.toFormData t ht).dtnInv) := by
      rw [opMat_conjL]; rfl
    rw [this, ← opMat_add]
    show opMat e _ = _
    congr 1; abel
  have hNd : (ntdMat4 Ff e ht).det = (ntdMat4 Fc e ht).det * (1 + S * Hm).det := by
    rw [hN, Matrix.det_mul, hdet]
  have ha : (ntdMat4 Fc e ht).det ≠ 0 := right_ne_zero_of_mul_eq_one mc
  have hf : (ntdMat4 Ff e ht).det ≠ 0 := right_ne_zero_of_mul_eq_one mf
  have hb : (1 + S * Hm).det ≠ 0 := by
    intro h0; rw [hNd, h0, mul_zero] at hf; exact hf rfl
  rw [eq_inv_of_mul_eq_one_left mf, eq_inv_of_mul_eq_one_left mc, Real.log_inv, Real.log_inv,
    hNd, Real.log_mul ha hb]
  ring

theorem abs_mul_opMat_le {e e' : ι → B} (he : Orthonormal ℝ e) (he' : Orthonormal ℝ e')
    (T X : B →L[ℝ] B) (i j : ι) :
    |(opMat e' T * opMat e X) i j| ≤ Fintype.card ι * (‖T‖ * ‖X‖) := by
  rw [Matrix.mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have : ∀ k ∈ Finset.univ, |opMat e' T i k * opMat e X k j| ≤ ‖T‖ * ‖X‖ := fun k _ => by
    rw [abs_mul]
    exact mul_le_mul (abs_opMat_le he' T i k) (abs_opMat_le he X k j) (abs_nonneg _)
      (norm_nonneg _)
  refine (Finset.sum_le_sum this).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Large-`λ` comparison of the constant-mode Schur determinants.** If `R_c` is coercive on
`C⊥ = ker (proj e)` for large `λ` and `λ² ‖R_f(λ) − U R_c(λ) U⁻¹‖ → 0`, then
`log det s_f(λ) − log det s_c(λ) → 0`. -/
theorem tendsto_log_frameSchurDet_sub (Ff : ClosedForm V B H) (Fc : ClosedForm V' B H')
    {e : ι → B} (he : Orthonormal ℝ e) (U : B ≃ₗᵢ[ℝ] B) (hU : conjL U (proj e) = proj e)
    {c : ℝ} (hc : 0 < c)
    (hcc : ∀ᶠ t in atTop, ∀ φ, proj e φ = 0 → c * ‖φ‖ ^ 2 ≤ ⟪Fc.R t φ, φ⟫)
    (hE : Tendsto (fun t => t ^ 2 * ‖Ff.R t - conjL U (Fc.R t)‖) atTop (𝓝 0)) :
    Tendsto (fun t => Real.log (frameSchurDet Ff e t) - Real.log (frameSchurDet Fc e t))
      atTop (𝓝 0) := by
  set e' : ι → B := fun i => U.symm (e i)
  have he' : Orthonormal ℝ e' := he.comp_linearIsometryEquiv U.symm
  have hp : proj e' = proj e := proj_symm_of_conjL U hU
  -- the matrix `S_c H`
  let M : ℝ → Matrix ι ι ℝ := fun t => if ht : 0 < t then
    schurMat e' Fc.R t *
      opMat e ((Ff.toFormData t ht).dtnInv - conjL U (Fc.toFormData t ht).dtnInv) else 0
  have heq : ∀ᶠ t in atTop, -Real.log (1 + M t).det =
      Real.log (frameSchurDet Ff e t) - Real.log (frameSchurDet Fc e t) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [M, dif_pos ht]
    exact (log_frameSchurDet_sub_eq Ff Fc he U hU ht).symm
  refine Tendsto.congr' heq ?_
  -- constants
  set Cr := 2 * (rConst Fc 1 + 1)
  set Af := (‖Ff.γ‖ ^ 2 + 1) / Ff.cst
  set Ac := (‖Fc.γ‖ ^ 2 + 1) / Fc.cst
  set K := ScalarCmp.perpK c
  have hCr : 0 ≤ Cr := by have := rConst_nonneg Fc zero_le_one; positivity
  have hAf : 0 ≤ Af := by have := Ff.cst_pos; positivity
  have hAc : 0 ≤ Ac := by have := Fc.cst_pos; positivity
  have hK : 0 ≤ K := ScalarCmp.perpK_nonneg hc
  set κ := (Fintype.card ι : ℝ) * ((Cr + Cr ^ 2 * K) * (Af * Ac))
  have hM : Tendsto M atTop (𝓝 0) := by
    refine tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => ?_
    have hlim : Tendsto (fun t => κ * (t ^ 2 * ‖Ff.R t - conjL U (Fc.R t)‖)) atTop (𝓝 0) := by
      simpa using hE.const_mul κ
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 1, hcc] with t ht1 hct
    have ht : 0 < t := one_pos.trans_le ht1
    simp only [M, dif_pos ht, Real.norm_eq_abs]
    have hS : ‖schurOp e' (Fc.R t)‖ ≤ (Cr + Cr ^ 2 * K) * t ^ 2 := by
      have h1 := norm_schurOp_le he' (Fc.R t)
      have h2 := ScalarCmp.norm_perpInv_le_of_perp_coercive he' hc (T := Fc.R t)
        (fun φ hφ => hct φ (by rwa [← hp]))
      have h3 := norm_R_le_mul Fc ht1
      have h4 : ‖Fc.R t‖ ^ 2 ≤ (Cr * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h3 2
      have h5 : ‖Fc.R t‖ ^ 2 * ‖perpInv e' (Fc.R t)‖ ≤ (Cr * t) ^ 2 * K :=
        mul_le_mul h4 h2 (norm_nonneg _) (by positivity)
      have h6 : Cr * t ≤ Cr * t ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ hCr; nlinarith
      nlinarith
    have hX : ‖(Ff.toFormData t ht).dtnInv - conjL U (Fc.toFormData t ht).dtnInv‖ ≤
        Af * ‖Ff.R t - conjL U (Fc.R t)‖ * Ac := by
      rw [dtnInv_sub_conjL_eq Ff Fc U ht, norm_neg]
      refine (norm_mul_le _ _).trans ?_
      refine mul_le_mul ((norm_mul_le _ _).trans ?_) ?_ (norm_nonneg _) (by positivity)
      · exact mul_le_mul_of_nonneg_right (norm_dtnInv_le_of_one_le Ff ht1) (norm_nonneg _)
      · exact (norm_conjL_le U _).trans (norm_dtnInv_le_of_one_le Fc ht1)
    have hb := abs_mul_opMat_le he he' (schurOp e' (Fc.R t))
      ((Ff.toFormData t ht).dtnInv - conjL U (Fc.toFormData t ht).dtnInv) i j
    refine hb.trans ?_
    have hE0 := norm_nonneg (Ff.R t - conjL U (Fc.R t))
    calc (Fintype.card ι : ℝ) * (‖schurOp e' (Fc.R t)‖ *
          ‖(Ff.toFormData t ht).dtnInv - conjL U (Fc.toFormData t ht).dtnInv‖)
        ≤ (Fintype.card ι : ℝ) * (((Cr + Cr ^ 2 * K) * t ^ 2) *
          (Af * ‖Ff.R t - conjL U (Fc.R t)‖ * Ac)) := by
          gcongr
      _ = κ * (t ^ 2 * ‖Ff.R t - conjL U (Fc.R t)‖) := by ring
  have hcont : Continuous fun A : Matrix ι ι ℝ => (1 + A).det :=
    (continuous_const.add continuous_id).matrix_det
  have h1 : Tendsto (fun t => (1 + M t).det) atTop (𝓝 1) := by
    have := (hcont.tendsto 0).comp hM
    simpa using this
  have h2 := ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).neg
  simpa using h2

end Form

end ArithCoh.Jorgenson.JoLu.ScalarInf
