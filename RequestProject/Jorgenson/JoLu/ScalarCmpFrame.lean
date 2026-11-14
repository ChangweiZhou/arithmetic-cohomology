module

public import RequestProject.Jorgenson.JoLu.ScalarPerpFrame
public import RequestProject.Jorgenson.Gluing.CapDtNOperator

/-!
# R3e on `C⊥`, part 1: the frame of the four real constant modes

On the two-circle trace space `TwoCircleTraceSpace = Realify ℓ²(ℤ, ℂ) × Realify ℓ²(ℤ, ℂ)` the
constant functions on the two cut circles are the `n = 0` Fourier modes; as a **real** space they
are spanned by the four orthonormal vectors

  `constFrame = (δ₀, 0), (i δ₀, 0), (0, δ₀), (0, i δ₀)`.

* `constFrame_orthonormal`;
* `coeff_compl_proj_fst/_snd`: `Q = 1 − proj constFrame` kills exactly the `n = 0` coefficients;
* **`compress_modeBlockOp`**: for bounded block entries `c`,
  `Q (modeBlockOp c) Q = modeBlockOp (perpEntry c)` with `perpEntry c` the entries with the
  `n = 0` block set to `0` (twist-generic: no hypothesis on the entries other than boundedness);
* `traceNorm_compress_modeBlockOp_le`: `‖Q (modeBlockOp c) Q‖₁ ≤ 2 Σᵢⱼ Σ_{n ≠ 0} |cᵢⱼ(n)|`;
* **`conjL_proj_constFrame`**: a two-circle isometry built from mode relabellings fixing `0`
  (with unit phases), possibly swapping the two circles, preserves `proj constFrame`;
  `proj_symm_constFrame`: hence the pulled-back frame `U⁻¹ ∘ constFrame` has the same
  projection (so the `C⊥` trace `frameTrace` is the one of `constFrame`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCmp

/-! ### Coefficients -/

theorem down_modeVec_apply (k : ℤ) (a : ℂ) (n : ℤ) :
    down (modeVec k a) n = if n = k then a else 0 := by
  show (lp.single 2 k a : lp (fun _ : ℤ => ℂ) 2) n = _
  rw [lp.single_apply, Pi.single_apply]

theorem inner_modeVec_modeVec (k : ℤ) (a b : ℂ) :
    ⟪modeVec k a, modeVec k b⟫_ℝ = (conj a * b).re := by
  rw [inner_modeVec, down_modeVec_apply, if_pos rfl]

theorem inner_modeVec_modeVec_ne {k l : ℤ} (h : k ≠ l) (a b : ℂ) :
    ⟪modeVec k a, modeVec l b⟫_ℝ = 0 := by
  rw [inner_modeVec, down_modeVec_apply, if_neg h]; simp

theorem twoInl_fst (x : CircleTraceSpace) : (twoInl x).fst = x := rfl
theorem twoInl_snd (x : CircleTraceSpace) : (twoInl x).snd = 0 := rfl
theorem twoInr_fst (x : CircleTraceSpace) : (twoInr x).fst = 0 := rfl
theorem twoInr_snd (x : CircleTraceSpace) : (twoInr x).snd = x := rfl

theorem inner_twoInl (x : CircleTraceSpace) (φ : TwoCircleTraceSpace) :
    ⟪twoInl x, φ⟫_ℝ = ⟪x, φ.fst⟫_ℝ := by
  rw [inner_two, twoInl_fst, twoInl_snd, inner_zero_left, add_zero]

theorem inner_twoInr (x : CircleTraceSpace) (φ : TwoCircleTraceSpace) :
    ⟪twoInr x, φ⟫_ℝ = ⟪x, φ.snd⟫_ℝ := by
  rw [inner_two, twoInr_fst, twoInr_snd, inner_zero_left, zero_add]

/-- Extensionality on `TwoCircleTraceSpace` through the Fourier coefficients. -/
theorem two_ext {φ ψ : TwoCircleTraceSpace} (h₁ : ∀ n, down φ.fst n = down ψ.fst n)
    (h₂ : ∀ n, down φ.snd n = down ψ.snd n) : φ = ψ := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · exact lp.ext (funext h₁)
  · exact lp.ext (funext h₂)

theorem down_add (x y : CircleTraceSpace) (n : ℤ) : down (x + y) n = down x n + down y n := rfl
theorem down_sub (x y : CircleTraceSpace) (n : ℤ) : down (x - y) n = down x n - down y n := rfl
theorem down_zero (n : ℤ) : down (0 : CircleTraceSpace) n = 0 := rfl
theorem down_smul (r : ℝ) (x : CircleTraceSpace) (n : ℤ) :
    down (r • x) n = (r : ℂ) * down x n := rfl

theorem fst_add (φ ψ : TwoCircleTraceSpace) : (φ + ψ).fst = φ.fst + ψ.fst := rfl
theorem snd_add (φ ψ : TwoCircleTraceSpace) : (φ + ψ).snd = φ.snd + ψ.snd := rfl
theorem fst_sub (φ ψ : TwoCircleTraceSpace) : (φ - ψ).fst = φ.fst - ψ.fst := rfl
theorem snd_sub (φ ψ : TwoCircleTraceSpace) : (φ - ψ).snd = φ.snd - ψ.snd := rfl
theorem fst_smul (r : ℝ) (φ : TwoCircleTraceSpace) : (r • φ).fst = r • φ.fst := rfl
theorem snd_smul (r : ℝ) (φ : TwoCircleTraceSpace) : (r • φ).snd = r • φ.snd := rfl

/-- The coefficients of a mode-block operator with bounded entries. -/
theorem modeBlockOp_fst_coeff {c : Fin 2 → Fin 2 → ℤ → ℝ} {C : ℝ} (hc : ∀ i j n, |c i j n| ≤ C)
    (φ : TwoCircleTraceSpace) (n : ℤ) :
    down (modeBlockOp c φ).fst n = (c 0 0 n : ℂ) * down φ.fst n + (c 0 1 n : ℂ) * down φ.snd n := by
  show (lpMul (c 0 0) (down φ.fst) + lpMul (c 0 1) (down φ.snd)) n = _
  rw [lp.coeFn_add, Pi.add_apply, lpMul_apply (hc 0 0), lpMul_apply (hc 0 1)]

theorem modeBlockOp_snd_coeff {c : Fin 2 → Fin 2 → ℤ → ℝ} {C : ℝ} (hc : ∀ i j n, |c i j n| ≤ C)
    (φ : TwoCircleTraceSpace) (n : ℤ) :
    down (modeBlockOp c φ).snd n = (c 1 0 n : ℂ) * down φ.fst n + (c 1 1 n : ℂ) * down φ.snd n := by
  show (lpMul (c 1 0) (down φ.fst) + lpMul (c 1 1) (down φ.snd)) n = _
  rw [lp.coeFn_add, Pi.add_apply, lpMul_apply (hc 1 0), lpMul_apply (hc 1 1)]

/-! ### The frame -/

/-- **The four real constant modes** (real and imaginary `n = 0` on each cut circle). -/
def constFrame : Fin 4 → TwoCircleTraceSpace :=
  ![twoInl (modeVec 0 1), twoInl (modeVec 0 Complex.I), twoInr (modeVec 0 1),
    twoInr (modeVec 0 Complex.I)]

theorem constFrame_orthonormal : Orthonormal ℝ constFrame := by
  rw [orthonormal_iff_ite]
  have hl : ∀ x y : CircleTraceSpace, ⟪twoInl x, twoInl y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by
    rw [inner_twoInl, twoInl_fst]
  have hr : ∀ x y : CircleTraceSpace, ⟪twoInr x, twoInr y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y => by
    rw [inner_twoInr, twoInr_snd]
  have hlr : ∀ x y : CircleTraceSpace, ⟪twoInl x, twoInr y⟫_ℝ = 0 := fun x y => by
    rw [inner_twoInl, twoInr_fst, inner_zero_right]
  have hrl : ∀ x y : CircleTraceSpace, ⟪twoInr x, twoInl y⟫_ℝ = 0 := fun x y => by
    rw [inner_twoInr, twoInl_snd, inner_zero_right]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [constFrame, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, hl, hr, hlr, hrl, inner_modeVec_modeVec] <;> simp

/-- `proj constFrame` acts on the coefficients of the first circle as the `n = 0` cut-off. -/
theorem coeff_proj_fst (φ : TwoCircleTraceSpace) (n : ℤ) :
    down (proj constFrame φ).fst n = if n = 0 then down φ.fst 0 else 0 := by
  rw [proj_apply, Fin.sum_univ_four]
  simp only [constFrame, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, inner_twoInl, inner_twoInr,
    inner_modeVec_one, inner_modeVec_I, fst_add, fst_smul, twoInl_fst, twoInr_fst, smul_zero,
    add_zero, down_add, down_smul, down_modeVec_apply]
  split_ifs with h
  · subst h
    have := Complex.re_add_im (down φ.fst 0)
    simp only [mul_one]
    linear_combination this
  · simp

theorem coeff_proj_snd (φ : TwoCircleTraceSpace) (n : ℤ) :
    down (proj constFrame φ).snd n = if n = 0 then down φ.snd 0 else 0 := by
  rw [proj_apply, Fin.sum_univ_four]
  simp only [constFrame, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, inner_twoInl, inner_twoInr,
    inner_modeVec_one, inner_modeVec_I, snd_add, snd_smul, twoInl_snd, twoInr_snd, smul_zero,
    zero_add, down_add, down_smul, down_modeVec_apply]
  split_ifs with h
  · subst h
    have := Complex.re_add_im (down φ.snd 0)
    simp only [mul_one]
    linear_combination this
  · simp

/-- `Q = 1 − proj constFrame` kills the `n = 0` coefficients and keeps the others. -/
theorem coeff_compl_proj_fst (φ : TwoCircleTraceSpace) (n : ℤ) :
    down ((1 - proj constFrame) φ).fst n = if n = 0 then 0 else down φ.fst n := by
  rw [ContinuousLinearMap.sub_apply, fst_sub, down_sub, coeff_proj_fst]
  split_ifs with h
  · subst h; simp
  · simp

theorem coeff_compl_proj_snd (φ : TwoCircleTraceSpace) (n : ℤ) :
    down ((1 - proj constFrame) φ).snd n = if n = 0 then 0 else down φ.snd n := by
  rw [ContinuousLinearMap.sub_apply, snd_sub, down_sub, coeff_proj_snd]
  split_ifs with h
  · subst h; simp
  · simp

/-! ### Compressed mode blocks -/

/-- The block entries with the constant (`n = 0`) block removed. -/
def perpEntry (c : Fin 2 → Fin 2 → ℤ → ℝ) : Fin 2 → Fin 2 → ℤ → ℝ :=
  fun i j n => if n = 0 then 0 else c i j n

theorem abs_perpEntry_le {c : Fin 2 → Fin 2 → ℤ → ℝ} {C : ℝ} (hc : ∀ i j n, |c i j n| ≤ C) :
    ∀ i j n, |perpEntry c i j n| ≤ C := by
  intro i j n
  unfold perpEntry
  split_ifs
  · simpa using (abs_nonneg _).trans (hc i j n)
  · exact hc i j n

theorem perpEntry_sub (c d : Fin 2 → Fin 2 → ℤ → ℝ) :
    perpEntry (fun i j => c i j - d i j) = fun i j => perpEntry c i j - perpEntry d i j := by
  funext i j n; simp only [perpEntry, Pi.sub_apply]; split_ifs <;> simp

/-- **The `C⊥` compression of a mode-block operator** is the mode-block operator without its
constant block. -/
theorem compress_modeBlockOp {c : Fin 2 → Fin 2 → ℤ → ℝ} {C : ℝ}
    (hc : ∀ i j n, |c i j n| ≤ C) :
    (1 - proj constFrame) * modeBlockOp c * (1 - proj constFrame) =
      modeBlockOp (perpEntry c) := by
  have hc' := abs_perpEntry_le hc
  ext φ : 1
  simp only [ContinuousLinearMap.mul_apply]
  refine two_ext (fun n => ?_) (fun n => ?_)
  · rw [coeff_compl_proj_fst, modeBlockOp_fst_coeff hc, modeBlockOp_fst_coeff hc',
      coeff_compl_proj_fst, coeff_compl_proj_snd]
    unfold perpEntry
    split_ifs <;> simp
  · rw [coeff_compl_proj_snd, modeBlockOp_snd_coeff hc, modeBlockOp_snd_coeff hc',
      coeff_compl_proj_fst, coeff_compl_proj_snd]
    unfold perpEntry
    split_ifs <;> simp

/-- **`‖Q (modeBlockOp c) Q‖₁ ≤ 2 Σᵢⱼ Σₙ |perpEntry c|`** (bounded `c`, summable off `n = 0`). -/
theorem traceNorm_compress_modeBlockOp_le {c : Fin 2 → Fin 2 → ℤ → ℝ} {C : ℝ}
    (hc : ∀ i j n, |c i j n| ≤ C) (hs : ∀ i j, Summable fun n => |perpEntry c i j n|) :
    IsNuclear ((1 - proj constFrame) * modeBlockOp c * (1 - proj constFrame)) ∧
      traceNorm ((1 - proj constFrame) * modeBlockOp c * (1 - proj constFrame)) ≤
        2 * ∑ i, ∑ j, ∑' n, |perpEntry c i j n| := by
  rw [compress_modeBlockOp hc]
  exact traceNorm_modeBlockOp_le hs

/-! ### Isometries preserving the constants -/

/-- A mode relabelling fixing `0` (unit phases) maps the `n = 0` coefficient to itself up to
the phase `p 0`. -/
theorem modeRelabel_apply_zero (σ : ℤ ≃ ℤ) {p : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1) (f : L2Z) :
    modeRelabel σ hp f 0 = p 0 * f (σ 0) := rfl

theorem modeRelabel_proj_coeff (σ : ℤ ≃ ℤ) (hσ : σ 0 = 0) {p : ℤ → ℂ} (hp : ∀ n, ‖p n‖ = 1)
    (f : L2Z) (n : ℤ) :
    modeRelabel σ hp (lp.single 2 0 (f 0) : L2Z) n =
      (lp.single 2 0 ((modeRelabel σ hp f) 0) : L2Z) n := by
  rw [modeRelabel_apply, modeRelabel_apply, lp.single_apply, lp.single_apply, Pi.single_apply,
    Pi.single_apply, hσ]
  by_cases h : n = 0
  · subst h; simp [hσ]
  · have : σ n ≠ 0 := by
      intro h'; apply h; rw [← hσ] at h'; exact σ.injective h'
    simp [h, this]

/-- `proj constFrame` in terms of the coefficients: `(c₀ δ₀, c₀' δ₀)`. -/
theorem proj_constFrame_eq (φ : TwoCircleTraceSpace) :
    proj constFrame φ =
      WithLp.toLp 2 (up (lp.single 2 0 (down φ.fst 0)), up (lp.single 2 0 (down φ.snd 0))) := by
  refine two_ext (fun n => ?_) (fun n => ?_)
  · rw [coeff_proj_fst]
    show _ = (lp.single 2 0 (down φ.fst 0) : L2Z) n
    rw [lp.single_apply, Pi.single_apply]
  · rw [coeff_proj_snd]
    show _ = (lp.single 2 0 (down φ.snd 0) : L2Z) n
    rw [lp.single_apply, Pi.single_apply]

/-- **A swap-and-relabel isometry fixing the mode `0` preserves the constants**:
`U (proj constFrame) U⁻¹ = proj constFrame`. -/
theorem conjL_proj_constFrame (σ₁ σ₂ : ℤ ≃ ℤ) (h₁ : σ₁ 0 = 0) (h₂ : σ₂ 0 = 0) {p q : ℤ → ℂ}
    (hp : ∀ n, ‖p n‖ = 1) (hq : ∀ n, ‖q n‖ = 1) :
    conjL (swapRelabel (realifyIso (modeRelabel σ₁ hp)) (realifyIso (modeRelabel σ₂ hq)))
      (proj constFrame) = proj constFrame := by
  set U := swapRelabel (realifyIso (modeRelabel σ₁ hp)) (realifyIso (modeRelabel σ₂ hq))
  have hcomm : ∀ φ, U (proj constFrame φ) = proj constFrame (U φ) := by
    intro φ
    refine two_ext (fun n => ?_) (fun n => ?_)
    · rw [coeff_proj_fst]
      show (modeRelabel σ₂ hq (down (proj constFrame φ).snd)) n = _
      rw [proj_constFrame_eq]
      show (modeRelabel σ₂ hq (lp.single 2 0 (down φ.snd 0) : L2Z)) n = _
      rw [modeRelabel_proj_coeff σ₂ h₂ hq, lp.single_apply, Pi.single_apply]
      rfl
    · rw [coeff_proj_snd]
      show (modeRelabel σ₁ hp (down (proj constFrame φ).fst)) n = _
      rw [proj_constFrame_eq]
      show (modeRelabel σ₁ hp (lp.single 2 0 (down φ.fst 0) : L2Z)) n = _
      rw [modeRelabel_proj_coeff σ₁ h₁ hp, lp.single_apply, Pi.single_apply]
      rfl
  ext ψ : 1
  simp only [conjL, ContinuousLinearMap.comp_apply]
  show U (proj constFrame (U.symm ψ)) = _
  rw [hcomm]; simp

/-- If `U` preserves `proj constFrame`, the pulled-back frame `U⁻¹ ∘ constFrame` is orthonormal
with the same projection. -/
theorem proj_symm_constFrame (U : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace)
    (hU : conjL U (proj constFrame) = proj constFrame) :
    proj (fun i => U.symm (constFrame i)) = proj constFrame := by
  have h := ScalarPerp.conjL_proj U (ef := constFrame) (ec := fun i => U.symm (constFrame i))
    (fun i => by simp)
  rw [← hU] at h
  ext v
  have := congrArg (fun T => T (U v)) h
  simp only [conjL, ContinuousLinearMap.comp_apply] at this
  have e1 : (uLinv U) (U v) = v := by show U.symm (U v) = v; simp
  rw [e1] at this
  have hinj := U.injective
  exact hinj this

theorem orthonormal_symm_constFrame (U : TwoCircleTraceSpace ≃ₗᵢ[ℝ] TwoCircleTraceSpace) :
    Orthonormal ℝ (fun i => U.symm (constFrame i)) :=
  constFrame_orthonormal.comp_linearIsometryEquiv U.symm

/-- The frame trace only depends on the projection. -/
theorem frameTrace_congr {V W : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    (F : ClosedForm V TwoCircleTraceSpace W) {ι κ : Type*} [Fintype ι] [Fintype κ]
    {e : ι → TwoCircleTraceSpace} {e' : κ → TwoCircleTraceSpace} (h : proj e = proj e')
    (lam : ℝ) : ScalarPerp.frameTrace F e lam = ScalarPerp.frameTrace F e' lam := by
  unfold ScalarPerp.frameTrace perpInv bordered
  rw [h]

end ArithCoh.Jorgenson.JoLu.ScalarCmp
