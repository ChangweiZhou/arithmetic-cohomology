module

public import RequestProject.Jorgenson.Gluing.CollarDtNOperator
public import RequestProject.Jorgenson.Gluing.NSCylinderDtN
public import RequestProject.Jorgenson.Gluing.TraceNorm

/-!
# T6, part 4: trace norms of mode-block operators; the annulus DtN against the half-cylinder

On the two-circle trace space `B = TwoCircleTraceSpace` (two copies of `Realify ℓ²(ℤ, ℂ)`), a
**mode-block operator** `modeBlockOp c` acts in each Fourier mode `n` by the real `2 × 2` matrix
`(c i j n)` (`annulusDtNOp τ μ L = modeBlockOp (annulusOpEntry τ μ L)`, by definition).

* `realify_lpMul_rep`, **`traceNorm_realify_lpMul_le`**: the realified diagonal multiplier by a
  real sequence with `Σ |cₙ| < ∞` is nuclear with `‖M_c‖₁ ≤ 2 Σ |cₙ|` (explicit presentation over
  the real orthonormal vectors `eₙ = δₙ`, `fₙ = i δₙ`);
* **`traceNorm_modeBlockOp_le`**: `‖modeBlockOp c‖₁ ≤ 2 Σᵢⱼ Σₙ |cᵢⱼ(n)|`;
* `modeBlockOp_sub`: `modeBlockOp c − modeBlockOp d = modeBlockOp (c − d)` (`c` bounded,
  `c − d` absolutely summable);
* `halfCylEntry τ μ`: the trace-normalized blocks of the **half-cylinder** (infinite neck) DtN,
  `(¼ κ_ν I + (ν/4) diag(1, −1)) / w_ν`, the common limit of the annulus blocks (`L → ∞`) and of
  the cap blocks (cap length `→ ∞`);
* **`traceNorm_annulusDtNOp_sub_halfCyl_le`**: for the NS twist `τ = ½`, `L ≥ 2`, `μ > 0`:
  `‖annulusDtNOp ½ μ L − modeBlockOp (halfCylEntry ½ μ)‖₁ ≤ 16 e^{−L/2}`, and
  **`traceNorm_annulusDtNOp_sub_halfCyl_le_decay`**: for `L ≥ 4`,
  `≤ 16 (1 + √(4μ)) e^{−L/4} e^{−√(4μ) L/2}` (integrable in `μ`), from
  `norm_annulusDtN_sub_le` and `nsMode_sum_le(_decay)`.

This is the annulus half of `‖N_ann,L − N_cap‖₁ ≤ Σ_ν C κ_ν e^{−κ_ν L}`; the cap half
(`‖N_cap − modeBlockOp (halfCylEntry)‖₁`, from `capDtN` / `nsCap_sum_le`) needs the cap inner
DtN as an operator, which does not exist yet.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace ComplexConjugate
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.Convergence

/-! ### Real mode vectors -/

/-- The real vector `a δₙ` of `CircleTraceSpace`. -/
def modeVec (n : ℤ) (a : ℂ) : CircleTraceSpace := up (lp.single 2 n a)

theorem norm_modeVec (n : ℤ) (a : ℂ) : ‖modeVec n a‖ = ‖a‖ := by
  show ‖(lp.single 2 n a : lp (fun _ : ℤ => ℂ) 2)‖ = ‖a‖
  exact lp.norm_single (E := fun _ : ℤ => ℂ) (p := 2) (by norm_num) n a

theorem inner_modeVec (n : ℤ) (a : ℂ) (v : CircleTraceSpace) :
    ⟪modeVec n a, v⟫_ℝ = (conj a * down v n).re := by
  rw [inner_def, modeVec, down_up, lp.inner_single_left]
  simp [RCLike.inner_apply, mul_comm]

theorem inner_modeVec_one (n : ℤ) (v : CircleTraceSpace) :
    ⟪modeVec n 1, v⟫_ℝ = (down v n).re := by
  rw [inner_modeVec]; simp

theorem inner_modeVec_I (n : ℤ) (v : CircleTraceSpace) :
    ⟪modeVec n Complex.I, v⟫_ℝ = (down v n).im := by
  rw [inner_modeVec]; simp

theorem smul_modeVec (r : ℝ) (n : ℤ) (a : ℂ) : r • modeVec n a = modeVec n ((r : ℂ) * a) := by
  rw [modeVec, ← up_smul, modeVec, ← smul_eq_mul, lp.single_smul]

theorem modeVec_add (n : ℤ) (a b : ℂ) : modeVec n a + modeVec n b = modeVec n (a + b) := by
  rw [modeVec, modeVec, modeVec, lp.single_add]
  rfl

/-! ### The realified multiplier is nuclear -/

theorem abs_le_tsum_of_summable {c : ℤ → ℝ} (hc : Summable fun n => |c n|) (n : ℤ) :
    |c n| ≤ ∑' k, |c k| :=
  hc.le_tsum n fun _ _ => abs_nonneg _

/-- **The explicit nuclear presentation** of the realified multiplier by `c`, `Σ |cₙ| < ∞`:
`M_c v = Σₙ ⟪eₙ, v⟫ cₙ eₙ + ⟪fₙ, v⟫ cₙ fₙ`, `eₙ = δₙ`, `fₙ = i δₙ`. -/
def realifyLpMulRep {c : ℤ → ℝ} (hc : Summable fun n => |c n|) :
    NuclearRep (ℤ ⊕ ℤ) (Realify.map (lpMul c)) where
  x := Sum.elim (fun n => c n • modeVec n 1) (fun n => c n • modeVec n Complex.I)
  y := Sum.elim (fun n => modeVec n 1) (fun n => modeVec n Complex.I)
  summable := by
    refine Summable.sum _ ?_ ?_
    · refine hc.congr fun n => ?_
      show |c n| = ‖c n • modeVec n 1‖ * ‖modeVec n 1‖
      rw [norm_smul, norm_modeVec, Real.norm_eq_abs, norm_one, mul_one, mul_one]
    · refine hc.congr fun n => ?_
      show |c n| = ‖c n • modeVec n Complex.I‖ * ‖modeVec n Complex.I‖
      rw [norm_smul, norm_modeVec, Real.norm_eq_abs, Complex.norm_I, mul_one, mul_one]
  hasSum := by
    intro v
    have hC := abs_le_tsum_of_summable hc
    set f : ℤ ⊕ ℤ → CircleTraceSpace := fun i =>
      ⟪Sum.elim (fun n => modeVec n 1) (fun n => modeVec n Complex.I) i, v⟫_ℝ •
        Sum.elim (fun n => c n • modeVec n 1) (fun n => c n • modeVec n Complex.I) i with hf
    have hbd : ∀ (a : ℂ), ‖a‖ = 1 → ∀ n,
        ‖⟪modeVec n a, v⟫_ℝ • (c n • modeVec n a)‖ ≤ ‖v‖ * |c n| := by
      intro a ha n
      rw [norm_smul, norm_smul, norm_modeVec, ha, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
      have := abs_real_inner_le_norm (modeVec n a) v
      rw [norm_modeVec, ha, one_mul] at this
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    have s₁ : Summable (f ∘ Sum.inl) :=
      Summable.of_norm_bounded (hc.mul_left ‖v‖) (hbd 1 (by simp))
    have s₂ : Summable (f ∘ Sum.inr) :=
      Summable.of_norm_bounded (hc.mul_left ‖v‖) (hbd Complex.I (by simp))
    have hpt : ∀ n, (f ∘ Sum.inl) n + (f ∘ Sum.inr) n =
        up (lp.single 2 n ((c n : ℂ) * down v n)) := by
      intro n
      simp only [hf, Function.comp_apply, Sum.elim_inl, Sum.elim_inr, inner_modeVec_one,
        inner_modeVec_I, smul_modeVec, modeVec_add]
      rw [modeVec]
      congr 2
      have := Complex.re_add_im (down v n)
      linear_combination (c n : ℂ) * this
    have htot : HasSum (fun n => up (lp.single 2 n ((c n : ℂ) * down v n)))
        (Realify.map (lpMul c) v) := by
      have h := lp.hasSum_single (p := 2) (by norm_num) (lpMul c (down v))
      rw [Realify.map_apply]
      refine h.congr_fun fun n => ?_
      rw [lpMul_apply hC]
      rfl
    have hsum := s₁.hasSum.add s₂.hasSum
    have heq := (hsum.congr_fun fun n => (hpt n).symm).unique htot
    rw [← heq]
    exact HasSum.sum s₁.hasSum s₂.hasSum

theorem realifyLpMulRep_cost {c : ℤ → ℝ} (hc : Summable fun n => |c n|) :
    (realifyLpMulRep hc).cost = 2 * ∑' n, |c n| := by
  set g : ℤ ⊕ ℤ → ℝ := fun i => ‖(realifyLpMulRep hc).x i‖ * ‖(realifyLpMulRep hc).y i‖
    with hg
  have h₁ : HasSum (g ∘ Sum.inl) (∑' n, |c n|) :=
    hc.hasSum.congr_fun fun n => by
      show ‖c n • modeVec n 1‖ * ‖modeVec n 1‖ = |c n|
      rw [norm_smul, norm_modeVec, Real.norm_eq_abs, norm_one, mul_one, mul_one]
  have h₂ : HasSum (g ∘ Sum.inr) (∑' n, |c n|) :=
    hc.hasSum.congr_fun fun n => by
      show ‖c n • modeVec n Complex.I‖ * ‖modeVec n Complex.I‖ = |c n|
      rw [norm_smul, norm_modeVec, Real.norm_eq_abs, Complex.norm_I, mul_one, mul_one]
  have h := (HasSum.sum h₁ h₂).tsum_eq
  change ∑' i, g i = _
  rw [h]; ring

/-- **`‖M_c‖₁ ≤ 2 Σ |cₙ|`.** -/
theorem traceNorm_realify_lpMul_le {c : ℤ → ℝ} (hc : Summable fun n => |c n|) :
    IsNuclear (Realify.map (lpMul c)) ∧
      traceNorm (Realify.map (lpMul c)) ≤ 2 * ∑' n, |c n| :=
  ⟨IsNuclear.of_rep (realifyLpMulRep hc),
    (realifyLpMulRep hc).traceNorm_le.trans (realifyLpMulRep_cost hc).le⟩

theorem lpMul_sub {c d : ℤ → ℝ} {C D : ℝ} (hc : ∀ n, |c n| ≤ C) (hd : ∀ n, |d n| ≤ D) :
    lpMul (c - d) = lpMul c - lpMul d := by
  have hcd : ∀ n, |(c - d) n| ≤ C + D := fun n => by
    simp only [Pi.sub_apply]; exact (abs_sub _ _).trans (add_le_add (hc n) (hd n))
  ext f n
  rw [lpMul_apply hcd, ContinuousLinearMap.sub_apply, lp.coeFn_sub]
  simp only [Pi.sub_apply]
  rw [lpMul_apply hc, lpMul_apply hd, Complex.ofReal_sub, sub_mul]

/-! ### Mode-block operators -/

/-- The first injection `CircleTraceSpace → TwoCircleTraceSpace`. -/
def twoInl : CircleTraceSpace →L[ℝ] TwoCircleTraceSpace :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace).symm :
      CircleTraceSpace × CircleTraceSpace →L[ℝ] TwoCircleTraceSpace).comp
    (ContinuousLinearMap.inl ℝ CircleTraceSpace CircleTraceSpace)

/-- The second injection. -/
def twoInr : CircleTraceSpace →L[ℝ] TwoCircleTraceSpace :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace).symm :
      CircleTraceSpace × CircleTraceSpace →L[ℝ] TwoCircleTraceSpace).comp
    (ContinuousLinearMap.inr ℝ CircleTraceSpace CircleTraceSpace)

theorem norm_twoInl_le : ‖twoInl‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h : ‖twoInl x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [twoInl]
  rw [one_mul]
  exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h)

theorem norm_twoInr_le : ‖twoInr‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  have h : ‖twoInr x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; simp [twoInr]
  rw [one_mul]
  exact le_of_eq ((pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h)

theorem norm_twoFst_le : ‖twoFst‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => ?_
  have h : ‖twoFst φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, twoFst_apply]; nlinarith [sq_nonneg ‖φ.snd‖]
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

theorem norm_twoSnd_le : ‖twoSnd‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun φ => ?_
  have h : ‖twoSnd φ‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, twoSnd_apply]; nlinarith [sq_nonneg ‖φ.fst‖]
  rw [one_mul]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

/-- **The mode-block operator** with real `2 × 2` blocks `(c i j n)` in mode `n`. -/
def modeBlockOp (c : Fin 2 → Fin 2 → ℤ → ℝ) :
    TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ CircleTraceSpace CircleTraceSpace).symm :
      CircleTraceSpace × CircleTraceSpace →L[ℝ] TwoCircleTraceSpace).comp
    (((Realify.map (lpMul (c 0 0))).comp twoFst + (Realify.map (lpMul (c 0 1))).comp twoSnd).prod
      ((Realify.map (lpMul (c 1 0))).comp twoFst + (Realify.map (lpMul (c 1 1))).comp twoSnd))

theorem annulusDtNOp_eq_modeBlockOp (τ μ L : ℝ) :
    annulusDtNOp τ μ L = modeBlockOp (annulusOpEntry τ μ L) := rfl

theorem modeBlockOp_eq_sum (c : Fin 2 → Fin 2 → ℤ → ℝ) :
    modeBlockOp c =
      twoInl.comp ((Realify.map (lpMul (c 0 0))).comp twoFst) +
      twoInl.comp ((Realify.map (lpMul (c 0 1))).comp twoSnd) +
      (twoInr.comp ((Realify.map (lpMul (c 1 0))).comp twoFst) +
      twoInr.comp ((Realify.map (lpMul (c 1 1))).comp twoSnd)) := by
  ext φ : 1
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
    simp [modeBlockOp, twoInl, twoInr]

/-- One block term: `‖ι ∘ M ∘ π‖₁ ≤ ‖M‖₁`. -/
theorem traceNorm_block_le {ι' : CircleTraceSpace →L[ℝ] TwoCircleTraceSpace}
    {π' : TwoCircleTraceSpace →L[ℝ] CircleTraceSpace} (hι : ‖ι'‖ ≤ 1) (hπ : ‖π'‖ ≤ 1)
    {M : CircleTraceSpace →L[ℝ] CircleTraceSpace} (hM : IsNuclear M) :
    IsNuclear (ι'.comp (M.comp π')) ∧ traceNorm (ι'.comp (M.comp π')) ≤ traceNorm M := by
  refine ⟨(hM.comp_right π').comp_left ι', ?_⟩
  calc traceNorm (ι'.comp (M.comp π')) ≤ ‖ι'‖ * traceNorm (M.comp π') :=
        (hM.comp_right π').traceNorm_comp_left_le ι'
    _ ≤ 1 * (traceNorm M * 1) :=
        mul_le_mul hι ((hM.traceNorm_comp_right_le π').trans
          (mul_le_mul_of_nonneg_left hπ (traceNorm_nonneg _))) (traceNorm_nonneg _) zero_le_one
    _ = traceNorm M := by ring

/-- **`‖modeBlockOp c‖₁ ≤ 2 Σᵢⱼ Σₙ |cᵢⱼ(n)|`** (all four entry sequences absolutely summable). -/
theorem traceNorm_modeBlockOp_le {c : Fin 2 → Fin 2 → ℤ → ℝ}
    (hc : ∀ i j, Summable fun n => |c i j n|) :
    IsNuclear (modeBlockOp c) ∧
      traceNorm (modeBlockOp c) ≤ 2 * ∑ i, ∑ j, ∑' n, |c i j n| := by
  obtain ⟨n00, t00⟩ := traceNorm_realify_lpMul_le (hc 0 0)
  obtain ⟨n01, t01⟩ := traceNorm_realify_lpMul_le (hc 0 1)
  obtain ⟨n10, t10⟩ := traceNorm_realify_lpMul_le (hc 1 0)
  obtain ⟨n11, t11⟩ := traceNorm_realify_lpMul_le (hc 1 1)
  obtain ⟨b00, s00⟩ := traceNorm_block_le norm_twoInl_le norm_twoFst_le n00
  obtain ⟨b01, s01⟩ := traceNorm_block_le norm_twoInl_le norm_twoSnd_le n01
  obtain ⟨b10, s10⟩ := traceNorm_block_le norm_twoInr_le norm_twoFst_le n10
  obtain ⟨b11, s11⟩ := traceNorm_block_le norm_twoInr_le norm_twoSnd_le n11
  rw [modeBlockOp_eq_sum]
  refine ⟨(b00.add b01).add (b10.add b11), ?_⟩
  have h1 := traceNorm_add_le (b00.add b01) (b10.add b11)
  have h2 := traceNorm_add_le b00 b01
  have h3 := traceNorm_add_le b10 b11
  simp only [Fin.sum_univ_two]
  linarith

theorem summable_abs_bounded {c : ℤ → ℝ} (hc : Summable fun n => |c n|) :
    ∀ n, |c n| ≤ ∑' k, |c k| := abs_le_tsum_of_summable hc

theorem realify_map_sub (A A' : L2Z →L[ℂ] L2Z) :
    Realify.map (A - A') = Realify.map A - Realify.map A' := by
  ext x; rfl

/-- `modeBlockOp c − modeBlockOp d = modeBlockOp (c − d)` for bounded `c` and absolutely summable
`c − d`. -/
theorem modeBlockOp_sub {c d : Fin 2 → Fin 2 → ℤ → ℝ} {C : ℝ} (hc : ∀ i j n, |c i j n| ≤ C)
    (hcd : ∀ i j, Summable fun n => |c i j n - d i j n|) :
    modeBlockOp c - modeBlockOp d = modeBlockOp (fun i j => c i j - d i j) := by
  have hd : ∀ i j n, |d i j n| ≤ C + ∑' k, |c i j k - d i j k| := fun i j n => by
    have h1 := abs_le_tsum_of_summable (hcd i j) n
    calc |d i j n| = |c i j n - (c i j n - d i j n)| := by ring_nf
      _ ≤ |c i j n| + |c i j n - d i j n| := abs_sub _ _
      _ ≤ _ := add_le_add (hc i j n) h1
  have e : ∀ i j, lpMul (c i j - d i j) = lpMul (c i j) - lpMul (d i j) := fun i j =>
    lpMul_sub (hc i j) (hd i j)
  ext φ : 1
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_) <;>
  · simp only [modeBlockOp, e, realify_map_sub, ContinuousLinearMap.sub_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearEquiv.coe_coe,
      WithLp.prodContinuousLinearEquiv_symm_apply, WithLp.ofLp_sub, WithLp.ofLp_toLp,
      Prod.fst_sub, Prod.snd_sub]
    abel

/-! ### The annulus blocks against the half-cylinder -/

/-- **The trace-normalized half-cylinder blocks** `(¼ κ_ν I + (ν/4) diag(1, −1)) / w_ν`,
`ν = n + τ`, `κ_ν = √(ν² + 4μ)`. -/
def halfCylEntry (τ μ : ℝ) (i j : Fin 2) (n : ℤ) : ℝ :=
  (((1 / 4 : ℝ) • (collarKappa ((n : ℝ) + τ) μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) +
    (((n : ℝ) + τ) / 4) • (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ)) :
      Matrix (Fin 2) (Fin 2) ℝ) i j / traceWeight ((n : ℝ) + τ)

theorem annulusOpEntry_sub_halfCylEntry (τ μ L : ℝ) (i j : Fin 2) (n : ℤ) :
    annulusOpEntry τ μ L i j n - halfCylEntry τ μ i j n =
      (1 / 4) * (annulusDtN (collarKappa ((n : ℝ) + τ) μ) L -
        collarKappa ((n : ℝ) + τ) μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j /
        traceWeight ((n : ℝ) + τ) := by
  simp only [annulusOpEntry, halfCylEntry, spinAnnulusBlock, Matrix.add_apply, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul]
  ring

/-- The NS (`τ = ½`) per-mode bound: `Σᵢⱼ |annulus − half-cylinder| ≤ 2 κ e^{−κL}`. -/
theorem sum_abs_annulusOpEntry_sub_halfCyl_le {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 2 ≤ L) (n : ℤ) :
    ∑ i, ∑ j, |annulusOpEntry (1 / 2) μ L i j n - halfCylEntry (1 / 2) μ i j n| ≤
      2 * nsModeTerm L (4 * μ) n := by
  have hlam : (0 : ℝ) ≤ 4 * μ := by positivity
  have hκ := nsKappa_pos n hlam
  have hκL : 1 ≤ nsKappa n (4 * μ) * L := by nlinarith [half_le_nsKappa n hlam]
  have hN := norm_annulusDtN_sub_le hκ hκL
  have hw : 1 ≤ traceWeight ((n : ℝ) + 1 / 2) := le_max_left _ _
  have hpt : ∀ i j, |annulusOpEntry (1 / 2) μ L i j n - halfCylEntry (1 / 2) μ i j n| ≤
      (1 / 4) * |(annulusDtN (nsKappa n (4 * μ)) L -
        nsKappa n (4 * μ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| := by
    intro i j
    rw [annulusOpEntry_sub_halfCylEntry, ← nsKappa_eq_collarKappa, abs_div,
      abs_of_pos (by linarith : (0 : ℝ) < traceWeight ((n : ℝ) + 1 / 2)), abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    exact div_le_self (by positivity) hw
  calc ∑ i, ∑ j, |annulusOpEntry (1 / 2) μ L i j n - halfCylEntry (1 / 2) μ i j n|
      ≤ ∑ i, ∑ j, (1 / 4) * |(annulusDtN (nsKappa n (4 * μ)) L -
          nsKappa n (4 * μ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
    _ = (1 / 4) * ∑ i, ∑ j, |(annulusDtN (nsKappa n (4 * μ)) L -
          nsKappa n (4 * μ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j| := by
        simp only [Finset.mul_sum]
    _ ≤ (1 / 4) * (8 * nsKappa n (4 * μ) * Real.exp (-nsKappa n (4 * μ) * L)) :=
        mul_le_mul_of_nonneg_left hN (by norm_num)
    _ = 2 * nsModeTerm L (4 * μ) n := by simp only [nsModeTerm]; ring

theorem summable_annulusOpEntry_sub_halfCyl {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 2 ≤ L) (i j : Fin 2) :
    Summable fun n => |annulusOpEntry (1 / 2) μ L i j n - halfCylEntry (1 / 2) μ i j n| := by
  have hs := (nsMode_sum_le hL (by positivity : (0 : ℝ) ≤ 4 * μ)).1
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun n => ?_) (hs.mul_left 2)
  refine le_trans ?_ (sum_abs_annulusOpEntry_sub_halfCyl_le hμ hL n)
  have h1 : |annulusOpEntry (1 / 2) μ L i j n - halfCylEntry (1 / 2) μ i j n| ≤
      ∑ j', |annulusOpEntry (1 / 2) μ L i j' n - halfCylEntry (1 / 2) μ i j' n| :=
    Finset.single_le_sum (f := fun j' => |annulusOpEntry (1 / 2) μ L i j' n -
      halfCylEntry (1 / 2) μ i j' n|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have h2 : ∑ j', |annulusOpEntry (1 / 2) μ L i j' n - halfCylEntry (1 / 2) μ i j' n| ≤
      ∑ i', ∑ j', |annulusOpEntry (1 / 2) μ L i' j' n - halfCylEntry (1 / 2) μ i' j' n| :=
    Finset.single_le_sum (f := fun i' => ∑ j', |annulusOpEntry (1 / 2) μ L i' j' n -
      halfCylEntry (1 / 2) μ i' j' n|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
  exact h1.trans h2

/-- The summed entry error, bounded by the NS mode sum. -/
theorem sum_tsum_abs_annulusOpEntry_sub_halfCyl_le {μ L : ℝ} (hμ : 0 ≤ μ) (hL : 2 ≤ L) :
    ∑ i, ∑ j, ∑' n, |annulusOpEntry (1 / 2) μ L i j n - halfCylEntry (1 / 2) μ i j n| ≤
      2 * ∑' n, nsModeTerm L (4 * μ) n := by
  have hs := (nsMode_sum_le hL (by positivity : (0 : ℝ) ≤ 4 * μ)).1
  have hsum := summable_annulusOpEntry_sub_halfCyl hμ hL
  have e : ∑ i, ∑ j, ∑' n, |annulusOpEntry (1 / 2) μ L i j n - halfCylEntry (1 / 2) μ i j n| =
      ∑' n, ∑ i, ∑ j, |annulusOpEntry (1 / 2) μ L i j n - halfCylEntry (1 / 2) μ i j n| := by
    rw [Summable.tsum_finsetSum (fun i _ => summable_sum fun j _ => hsum i j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Summable.tsum_finsetSum (fun j _ => hsum i j)]
  rw [e, ← tsum_mul_left]
  exact Summable.tsum_le_tsum (fun n => sum_abs_annulusOpEntry_sub_halfCyl_le hμ hL n)
    (summable_sum fun i _ => summable_sum fun j _ => hsum i j) (hs.mul_left 2)

/-- **The NS annulus DtN against the half-cylinder, in trace norm**: for `μ > 0`, `L ≥ 2`,
`‖annulusDtNOp ½ μ L − modeBlockOp (halfCylEntry ½ μ)‖₁ ≤ 16 e^{−L/2}`. -/
theorem traceNorm_annulusDtNOp_sub_halfCyl_le {μ L : ℝ} (hμ : 0 < μ) (hL : 2 ≤ L) :
    IsNuclear (annulusDtNOp (1 / 2) μ L - modeBlockOp (halfCylEntry (1 / 2) μ)) ∧
      traceNorm (annulusDtNOp (1 / 2) μ L - modeBlockOp (halfCylEntry (1 / 2) μ)) ≤
        16 * Real.exp (-(L / 2)) := by
  have hL0 : 0 < L := by linarith
  have hsum := summable_annulusOpEntry_sub_halfCyl hμ.le hL
  rw [annulusDtNOp_eq_modeBlockOp,
    modeBlockOp_sub (fun i j n => abs_annulusOpEntry_le (1 / 2) hμ hL0 i j n) hsum]
  obtain ⟨hN, hT⟩ := traceNorm_modeBlockOp_le (c := fun i j => annulusOpEntry (1 / 2) μ L i j -
    halfCylEntry (1 / 2) μ i j) (fun i j => by simpa using hsum i j)
  refine ⟨hN, hT.trans ?_⟩
  have h1 := sum_tsum_abs_annulusOpEntry_sub_halfCyl_le hμ.le hL
  have h2 := (nsMode_sum_le hL (by positivity : (0 : ℝ) ≤ 4 * μ)).2
  simp only [Pi.sub_apply] at h1 ⊢
  nlinarith

/-- **Decay in `μ`**: for `L ≥ 4`,
`‖annulusDtNOp ½ μ L − modeBlockOp (halfCylEntry ½ μ)‖₁ ≤ 16 (1 + √(4μ)) e^{−L/4} e^{−√(4μ) L/2}`. -/
theorem traceNorm_annulusDtNOp_sub_halfCyl_le_decay {μ L : ℝ} (hμ : 0 < μ) (hL : 4 ≤ L) :
    traceNorm (annulusDtNOp (1 / 2) μ L - modeBlockOp (halfCylEntry (1 / 2) μ)) ≤
      16 * ((1 + Real.sqrt (4 * μ)) * Real.exp (-(L / 4)) *
        Real.exp (-(Real.sqrt (4 * μ) * L / 2))) := by
  have hL2 : 2 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hsum := summable_annulusOpEntry_sub_halfCyl hμ.le hL2
  rw [annulusDtNOp_eq_modeBlockOp,
    modeBlockOp_sub (fun i j n => abs_annulusOpEntry_le (1 / 2) hμ hL0 i j n) hsum]
  obtain ⟨-, hT⟩ := traceNorm_modeBlockOp_le (c := fun i j => annulusOpEntry (1 / 2) μ L i j -
    halfCylEntry (1 / 2) μ i j) (fun i j => by simpa using hsum i j)
  refine hT.trans ?_
  have h1 := sum_tsum_abs_annulusOpEntry_sub_halfCyl_le hμ.le hL2
  have h2 := (nsMode_sum_le_decay hL (by positivity : (0 : ℝ) ≤ 4 * μ)).2
  simp only [Pi.sub_apply] at h1 ⊢
  nlinarith

end ArithCoh.Jorgenson.Gluing.Convergence
