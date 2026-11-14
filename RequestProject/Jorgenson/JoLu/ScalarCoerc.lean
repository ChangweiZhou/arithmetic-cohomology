module

public import RequestProject.Jorgenson.JoLu.ScalarCapModeOp

/-!
# R3e on `C⊥`: uniform coercivity of the scalar DtN maps from the conjugation symmetry

The twist-`0` annulus block `spinAnnulusBlock n μ L = ¼ annulusDtN κₙ L + (n/4) diag(1, −1)`
(`κₙ = √(n² + 4μ)`) is positive semidefinite but **not** uniformly coercive: its least eigenvalue
is `¼ (a − √(n² + b²))`, `a = κ coth κL`, `b = −κ csch κL`, which tends to `0` as `μ → 0`
(at `μ = 0` the trace of `zⁿ` has zero `∂̄`-energy). The `±n/4` boundary terms come from
`¼ ∫ (g' − n g)² = ¼ ∫ (g'² + n² g²) − (n/4)[g²]` and cancel against the opposite boundary terms
of the exterior (Stokes: on a closed surface `∫ |∂̄u|² = ∫ |∂u|²`). Here this cancellation is
encoded by the **conjugation `traceConj`** of the trace space, `(Cφ)ₙ = conj φ₋ₙ` on both
circles (the trace of `ū`): `C` maps mode `n` to mode `−n`, the twist terms change sign, and the
**per-mode identity**

  `spinAnnulusBlock n μ L + spinAnnulusBlock (−n) μ L = ½ annulusDtN κₙ L`

(`κ₋ₙ = κₙ`, `w₋ₙ = wₙ`) leaves the Laplace DtN, `quad (annulusDtN κ L) x y ≥ (κ/2)(x² + y²)` for
`κ L ≥ 2` (`E = e^{−κL} ≤ ⅓`). In trace normalization (`wₙ = |n| ≤ κₙ`) this is `≥ ¼` per mode
`n ≠ 0`, uniformly in `μ > 0` and `L ≥ 2`.

* `lpConj`, `circConj`, **`traceConj`** and its coefficients;
* `modeBF c n a b`: the per-mode quadratic form of `modeBlockOp c`; `hasSum_inner_modeBlockOp`;
* **`modeBlockOp_conj_lower`**: if `k (|a|² + |b|²) ≤ modeBF c n a b + modeBF c (−n) a b` for every
  `n ≠ 0`, then `k ‖φ‖² ≤ ⟪Mφ, φ⟫ + ⟪M Cφ, Cφ⟫` on `C⊥`;
* **`annulus_conj_lower`** (`k = ¼`, `L ≥ 2`, `μ > 0`) and **`scInnerDtN_conj_lower`**
  (cap inner DtN, `T ≥ 1`, Robin data `≥ 0`, `μ > 0`; `k = 2π · ¼`);
* **`perp_coercive_of_conj`**: for `R = R_o + N` with `R_o ≥ 0`, `⟪R Cφ, Cφ⟫ ≤ ⟪Rφ, φ⟫` and the
  symmetrized lower bound `2c ‖φ‖² ≤ ⟪Nφ, φ⟫ + ⟪N Cφ, Cφ⟫` on `C⊥`: `c ‖φ‖² ≤ ⟪Rφ, φ⟫` on `C⊥`;
* `FormConj F`: a form-level conjugation (`q`, `‖ι·‖` invariant, `γ ∘ C = traceConj ∘ γ`);
  **`FormConj.inner_R_traceConj_le`**.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ComplexConjugate
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp ArithCoh.Jorgenson.JoLu.ScalarPerp
open ArithCoh.Jorgenson.JoLu.ScalarCmp ArithCoh.Jorgenson.JoLu.ScalarCapMode

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCoerc

/-! ### The conjugation of the trace space -/

/-- `(Cf)ₙ = conj f₋ₙ` on `ℓ²(ℤ)`. -/
def lpConj (f : L2Z) : L2Z :=
  ⟨fun n => conj ((f : ℤ → ℂ) (-n)), by
    have hp : 0 < (2 : ENNReal).toReal := by norm_num
    have hf := (memℓp_gen_iff hp).1 f.2
    refine (memℓp_gen_iff hp).2 ?_
    have h : Summable ((fun n : ℤ => ‖(f : ℤ → ℂ) n‖ ^ (2 : ENNReal).toReal) ∘ (Equiv.neg ℤ)) :=
      (Equiv.neg ℤ).summable_iff.2 hf
    simpa [Function.comp_def] using h⟩

theorem lpConj_apply (f : L2Z) (n : ℤ) : (lpConj f : ℤ → ℂ) n = conj ((f : ℤ → ℂ) (-n)) := rfl

/-- The conjugation of one circle. -/
def circConj (x : CircleTraceSpace) : CircleTraceSpace := up (lpConj (down x))

/-- **The conjugation of the two-circle trace space** (the trace of `ū`). -/
def traceConj (φ : TwoCircleTraceSpace) : TwoCircleTraceSpace :=
  WithLp.toLp 2 (circConj φ.fst, circConj φ.snd)

theorem traceConj_fst_coeff (φ : TwoCircleTraceSpace) (n : ℤ) :
    down (traceConj φ).fst n = conj (down φ.fst (-n)) := rfl

theorem traceConj_snd_coeff (φ : TwoCircleTraceSpace) (n : ℤ) :
    down (traceConj φ).snd n = conj (down φ.snd (-n)) := rfl

/-! ### The per-mode quadratic form of a mode-block operator -/

/-- The `n`-th term of `⟪modeBlockOp c φ, φ⟫` at coefficients `(a, b)`. -/
def modeBF (c : Fin 2 → Fin 2 → ℤ → ℝ) (n : ℤ) (a b : ℂ) : ℝ :=
  c 0 0 n * Complex.normSq a + c 0 1 n * (conj b * a).re + c 1 0 n * (conj a * b).re +
    c 1 1 n * Complex.normSq b

theorem modeBF_conj (c : Fin 2 → Fin 2 → ℤ → ℝ) (n : ℤ) (a b : ℂ) :
    modeBF c n (conj a) (conj b) = modeBF c n a b := by
  simp only [modeBF, Complex.normSq_conj, Complex.conj_conj, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

theorem re_inner_self_eq (a : ℂ) : (inner ℂ a a).re = Complex.normSq a := by
  rw [inner_self_eq_norm_sq_to_K]; simp [Complex.normSq_eq_norm_sq, ← Complex.ofReal_pow]

theorem hasSum_inner_modeBlockOp {c : Fin 2 → Fin 2 → ℤ → ℝ} {C : ℝ}
    (hc : ∀ i j n, |c i j n| ≤ C) (φ : TwoCircleTraceSpace) :
    HasSum (fun n => modeBF c n (down φ.fst n) (down φ.snd n)) ⟪modeBlockOp c φ, φ⟫_ℝ := by
  have h1 := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ)
    (down (modeBlockOp c φ).fst) (down φ.fst))
  have h2 := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ)
    (down (modeBlockOp c φ).snd) (down φ.snd))
  have h := h1.add h2
  rw [CollarDtN.inner_two, inner_def, inner_def]
  convert h using 1
  funext n
  simp only [Complex.reCLM_apply, RCLike.inner_apply']
  rw [modeBlockOp_fst_coeff hc, modeBlockOp_snd_coeff hc]
  simp only [modeBF, map_add, map_mul, Complex.conj_ofReal, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
    Complex.mul_im, Complex.add_im]
  ring

theorem hasSum_norm_sq (φ : TwoCircleTraceSpace) :
    HasSum (fun n => Complex.normSq (down φ.fst n) + Complex.normSq (down φ.snd n)) (‖φ‖ ^ 2) := by
  have h1 := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) (down φ.fst) (down φ.fst))
  have h2 := Complex.reCLM.hasSum (lp.hasSum_inner (𝕜 := ℂ) (down φ.snd) (down φ.snd))
  have h := h1.add h2
  rw [← real_inner_self_eq_norm_sq, CollarDtN.inner_two, inner_def, inner_def]
  convert h using 1
  funext n
  simp only [Complex.reCLM_apply, re_inner_self_eq]

theorem coeff_zero_of_perp {φ : TwoCircleTraceSpace} (hφ : proj constFrame φ = 0) :
    down φ.fst 0 = 0 ∧ down φ.snd 0 = 0 := by
  have h1 := coeff_proj_fst φ 0
  have h2 := coeff_proj_snd φ 0
  rw [hφ] at h1 h2
  simp only [if_pos rfl] at h1 h2
  exact ⟨h1.symm, h2.symm⟩

/-- **The conjugation-symmetrized lower bound of a mode-block operator on `C⊥`.** -/
theorem modeBlockOp_conj_lower {c : Fin 2 → Fin 2 → ℤ → ℝ} {C : ℝ}
    (hc : ∀ i j n, |c i j n| ≤ C) {k : ℝ}
    (hk : ∀ n : ℤ, n ≠ 0 → ∀ a b : ℂ,
      k * (Complex.normSq a + Complex.normSq b) ≤ modeBF c n a b + modeBF c (-n) a b)
    {φ : TwoCircleTraceSpace} (hφ : proj constFrame φ = 0) :
    k * ‖φ‖ ^ 2 ≤ ⟪modeBlockOp c φ, φ⟫_ℝ + ⟪modeBlockOp c (traceConj φ), traceConj φ⟫_ℝ := by
  obtain ⟨h0₁, h0₂⟩ := coeff_zero_of_perp hφ
  have hA := hasSum_inner_modeBlockOp hc φ
  have hB := hasSum_inner_modeBlockOp hc (traceConj φ)
  have hB' : HasSum (fun n => modeBF c (-n) (down φ.fst n) (down φ.snd n))
      ⟪modeBlockOp c (traceConj φ), traceConj φ⟫_ℝ := by
    have := (Equiv.neg ℤ).hasSum_iff.2 hB
    refine this.congr_fun fun n => ?_
    simp only [Function.comp_apply, Equiv.neg_apply, traceConj_fst_coeff, traceConj_snd_coeff,
      neg_neg, modeBF_conj]
  have hN := (hasSum_norm_sq φ).mul_left k
  refine hasSum_le (fun n => ?_) hN (hA.add hB')
  by_cases hn : n = 0
  · subst hn
    simp only [h0₁, h0₂, modeBF, map_zero, Complex.normSq_zero, zero_mul, Complex.zero_re,
      mul_zero, add_zero, le_refl]
  · exact hk n hn _ _

/-! ### The annulus -/

/-- `quad (annulusDtN κ L) x y ≥ (κ/2)(x² + y²)` for `κ > 0`, `κ L ≥ 2`. -/
theorem quad_annulusDtN_lower {κ L : ℝ} (hκ : 0 < κ) (hL : 2 ≤ κ * L) (x y : ℝ) :
    κ / 2 * (x ^ 2 + y ^ 2) ≤ quad (annulusDtN κ L) x y := by
  set E := Real.exp (-κ * L) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hE3 : E ≤ 1 / 3 := by
    have h1 : E ≤ Real.exp (-2) := Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-2) ≤ 1 / 3 := by
      have := Real.add_one_le_exp (2 : ℝ)
      rw [Real.exp_neg]
      rw [inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith
    linarith
  have hE2 : Real.exp (-2 * κ * L) = E ^ 2 := by rw [exp_neg_two_mul]
  have hd : 0 < 1 - E ^ 2 := by nlinarith
  simp only [quad, annulusDtN, hE2, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.head_cons]
  rw [← hE]
  have key : κ / 2 * (x ^ 2 + y ^ 2) * (1 - E ^ 2) ≤
      κ * ((1 + E ^ 2) * (x ^ 2 + y ^ 2) - 4 * E * x * y) := by
    have h3 : 0 ≤ (1 - 3 * E) * (1 - E) := by nlinarith
    have h4 : 4 * E * x * y ≤ 2 * E * (x ^ 2 + y ^ 2) := by nlinarith [sq_nonneg (x - y)]
    have hS : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    have inner : 0 ≤ (1 + E ^ 2) * (x ^ 2 + y ^ 2) - 4 * E * x * y -
        1 / 2 * (x ^ 2 + y ^ 2) * (1 - E ^ 2) := by
      nlinarith [mul_nonneg hS h3]
    nlinarith [mul_nonneg hκ.le inner]
  have e : x * (κ * (1 + E ^ 2) / (1 - E ^ 2) * x + -(2 * κ * E) / (1 - E ^ 2) * y) +
      y * (-(2 * κ * E) / (1 - E ^ 2) * x + κ * (1 + E ^ 2) / (1 - E ^ 2) * y) =
      κ * ((1 + E ^ 2) * (x ^ 2 + y ^ 2) - 4 * E * x * y) / (1 - E ^ 2) := by
    field_simp; ring
  rw [e, le_div_iff₀ hd]
  exact key

/-- **The per-mode identity**: `spinAnnulusBlock n + spinAnnulusBlock (−n) = ½ annulusDtN κₙ`. -/
theorem spinAnnulusBlock_add_neg (n : ℤ) (μ L : ℝ) (i j : Fin 2) :
    spinAnnulusBlock ((n : ℝ) + 0) μ L i j + spinAnnulusBlock (((-n : ℤ) : ℝ) + 0) μ L i j =
      1 / 2 * annulusDtN (collarKappa (n : ℝ) μ) L i j := by
  rw [spinAnnulusBlock_apply, spinAnnulusBlock_apply, add_zero, add_zero, collarKappa_int_neg]
  push_cast; ring

theorem annulusDtN_symm (κ L : ℝ) : annulusDtN κ L 1 0 = annulusDtN κ L 0 1 := by
  simp [annulusDtN]

/-- **The symmetrized annulus mode bound** (`k = ¼`, `L ≥ 2`, `μ > 0`, `n ≠ 0`). -/
theorem annulus_mode_lower {μ L : ℝ} (hμ : 0 < μ) (hL : 2 ≤ L) {n : ℤ} (hn : n ≠ 0) (a b : ℂ) :
    1 / 4 * (Complex.normSq a + Complex.normSq b) ≤
      modeBF (annulusOpEntry 0 μ L) n a b + modeBF (annulusOpEntry 0 μ L) (-n) a b := by
  set κ := collarKappa (n : ℝ) μ
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := ScalarCmp.one_le_abs_of_ne hn
  have hκn : |(n : ℝ)| ≤ κ := abs_le_collarKappa' _ hμ.le
  have hκ : 0 < κ := by linarith
  have hw : traceWeight ((n : ℝ) + 0) = |(n : ℝ)| := by
    rw [add_zero, traceWeight, max_eq_right hn1]
  have hw' : traceWeight (((-n : ℤ) : ℝ) + 0) = |(n : ℝ)| := by
    rw [add_zero, traceWeight_int_neg, traceWeight, max_eq_right hn1]
  have hsum : ∀ i j, annulusOpEntry 0 μ L i j n + annulusOpEntry 0 μ L i j (-n) =
      1 / 2 * annulusDtN κ L i j / |(n : ℝ)| := fun i j => by
    unfold annulusOpEntry
    rw [hw, hw', ← add_div, spinAnnulusBlock_add_neg]
  have e : modeBF (annulusOpEntry 0 μ L) n a b + modeBF (annulusOpEntry 0 μ L) (-n) a b =
      1 / 2 / |(n : ℝ)| * (quad (annulusDtN κ L) a.re b.re + quad (annulusDtN κ L) a.im b.im) := by
    have e1 : modeBF (annulusOpEntry 0 μ L) n a b + modeBF (annulusOpEntry 0 μ L) (-n) a b =
        (annulusOpEntry 0 μ L 0 0 n + annulusOpEntry 0 μ L 0 0 (-n)) * Complex.normSq a +
        (annulusOpEntry 0 μ L 0 1 n + annulusOpEntry 0 μ L 0 1 (-n)) * (conj b * a).re +
        (annulusOpEntry 0 μ L 1 0 n + annulusOpEntry 0 μ L 1 0 (-n)) * (conj a * b).re +
        (annulusOpEntry 0 μ L 1 1 n + annulusOpEntry 0 μ L 1 1 (-n)) * Complex.normSq b := by
      unfold modeBF; ring
    rw [e1, hsum, hsum, hsum, hsum, annulusDtN_symm]
    simp only [quad, Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    have hs : annulusDtN κ L 1 1 = annulusDtN κ L 0 0 := by simp [annulusDtN]
    rw [hs, annulusDtN_symm]
    field_simp
    ring
  rw [e]
  have hκL : 2 ≤ κ * L := by nlinarith
  have q1 := quad_annulusDtN_lower hκ hκL a.re b.re
  have q2 := quad_annulusDtN_lower hκ hκL a.im b.im
  have hn0 : 0 < |(n : ℝ)| := by linarith
  have hab : 0 ≤ Complex.normSq a + Complex.normSq b :=
    add_nonneg (Complex.normSq_nonneg a) (Complex.normSq_nonneg b)
  have hsq : Complex.normSq a + Complex.normSq b = (a.re ^ 2 + b.re ^ 2) + (a.im ^ 2 + b.im ^ 2) := by
    simp only [Complex.normSq_apply]; ring
  set S := Complex.normSq a + Complex.normSq b
  have h1 : 1 / 2 / |(n : ℝ)| * (κ / 2 * S) ≤
      1 / 2 / |(n : ℝ)| * (quad (annulusDtN κ L) a.re b.re + quad (annulusDtN κ L) a.im b.im) :=
    mul_le_mul_of_nonneg_left (by rw [hsq]; linarith) (by positivity)
  have h2 : 1 / 4 * S ≤ 1 / 2 / |(n : ℝ)| * (κ / 2 * S) := by
    rw [show 1 / 2 / |(n : ℝ)| * (κ / 2 * S) = κ * S / (4 * |(n : ℝ)|) by field_simp; ring,
      le_div_iff₀ (by positivity)]
    nlinarith
  linarith

theorem abs_annulusOpEntry_zero_le {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (i j : Fin 2) (n : ℤ) :
    |annulusOpEntry 0 μ L i j n| ≤ annulusOpBound μ L :=
  abs_annulusOpEntry_le 0 hμ hL i j n

/-- **The annulus on `C⊥`**: `¼ ‖φ‖² ≤ ⟪Aφ, φ⟫ + ⟪A Cφ, Cφ⟫`, `A = annulusDtNOp 0 μ L`
(`μ > 0`, `L ≥ 2`). -/
theorem annulus_conj_lower {μ L : ℝ} (hμ : 0 < μ) (hL : 2 ≤ L) {φ : TwoCircleTraceSpace}
    (hφ : proj constFrame φ = 0) :
    1 / 4 * ‖φ‖ ^ 2 ≤ ⟪annulusDtNOp 0 μ L φ, φ⟫_ℝ +
      ⟪annulusDtNOp 0 μ L (traceConj φ), traceConj φ⟫_ℝ := by
  rw [annulusDtNOp_eq_modeBlockOp]
  exact modeBlockOp_conj_lower (abs_annulusOpEntry_zero_le hμ (by linarith))
    (fun n hn a b => annulus_mode_lower hμ hL hn a b) hφ

/-! ### The cap inner DtN -/

/-- `capDtN κ T b ≥ κ/2` for `κ ≥ 1`, `T ≥ 1`, `b ≥ 0`. -/
theorem capDtN_lower {κ T b : ℝ} (hκ : 1 ≤ κ) (hT : 1 ≤ T) (hb : 0 ≤ b) :
    κ / 2 ≤ capDtN κ T b := by
  have hκ0 : 0 < κ := by linarith
  have hr := abs_capReflection_le (T := T) hκ0 hb
  set r := capReflection κ T b
  have h3 : Real.exp (-2 * κ * T) ≤ 1 / 3 := by
    have h1 : Real.exp (-2 * κ * T) ≤ Real.exp (-2) :=
      Real.exp_le_exp.2 (by nlinarith [mul_le_mul hκ hT zero_le_one hκ0.le])
    have h2 : Real.exp (-2) ≤ 1 / 3 := by
      have := Real.add_one_le_exp (2 : ℝ)
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]
      linarith
    linarith
  have hr3 : |r| ≤ 1 / 3 := hr.trans h3
  have hr1 := (abs_le.1 hr3).1
  have hr2 := (abs_le.1 hr3).2
  have hpos : 0 < 1 + r := by linarith
  unfold capDtN
  rw [le_div_iff₀ hpos]
  nlinarith

theorem modeBF_diagBlock (d₀ d₁ : ℤ → ℝ) (n : ℤ) (a b : ℂ) :
    modeBF (diagBlock d₀ d₁) n a b = d₀ n * Complex.normSq a + d₁ n * Complex.normSq b := by
  simp [modeBF, diagBlock]

theorem scDiskEntry_add_neg_lower {μ T : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {b : ℤ → ℝ}
    (hb : ∀ n, 0 ≤ b n) {n : ℤ} (hn : n ≠ 0) :
    1 / 4 ≤ scDiskEntry (scCutDtN T μ b) n + scDiskEntry (scCutDtN T μ b) (-n) := by
  have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := ScalarCmp.one_le_abs_of_ne hn
  have hκn : |(n : ℝ)| ≤ collarKappa (n : ℝ) μ := abs_le_collarKappa' _ hμ.le
  have hκ1 : 1 ≤ collarKappa (n : ℝ) μ := hn1.trans hκn
  have h1 := capDtN_lower hκ1 hT (hb n)
  have h2 := capDtN_lower hκ1 hT (hb (-n))
  have hw : traceWeight (n : ℝ) = |(n : ℝ)| := by rw [traceWeight, max_eq_right hn1]
  unfold scDiskEntry scCutDtN
  rw [traceWeight_int_neg, collarKappa_int_neg, hw]
  have hn0 : 0 < |(n : ℝ)| := by linarith
  rw [← add_div, le_div_iff₀ hn0]
  push_cast
  nlinarith

/-- **The cap inner DtN on `C⊥`**: `2π · ¼ ‖φ‖² ≤ ⟪Nφ, φ⟫ + ⟪N Cφ, Cφ⟫`,
`N = scInnerDtN T μ b₁ b₂` (`μ > 0`, `T ≥ 1`, `b₁, b₂ ≥ 0`). -/
theorem scInnerDtN_conj_lower {μ T : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T) {b₁ b₂ : ℤ → ℝ}
    (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n) {φ : TwoCircleTraceSpace}
    (hφ : proj constFrame φ = 0) :
    2 * π * (1 / 4) * ‖φ‖ ^ 2 ≤ ⟪scInnerDtN T μ b₁ b₂ φ, φ⟫_ℝ +
      ⟪scInnerDtN T μ b₁ b₂ (traceConj φ), traceConj φ⟫_ℝ := by
  obtain ⟨K₁, hK₁⟩ := exists_abs_scDiskEntry_le hμ hT hb₁
  obtain ⟨K₂, hK₂⟩ := exists_abs_scDiskEntry_le hμ hT hb₂
  have hc : ∀ i j n, |diagBlock (scDiskEntry (scCutDtN T μ b₁)) (scDiskEntry (scCutDtN T μ b₂))
      i j n| ≤ max K₁ K₂ := by
    intro i j n
    have h0 : 0 ≤ max K₁ K₂ := (abs_nonneg _).trans ((hK₁ 0).trans (le_max_left _ _))
    fin_cases i <;> fin_cases j <;> simp [diagBlock]
    · exact Or.inl (hK₁ n)
    · exact Or.inl ((abs_nonneg _).trans (hK₁ 0))
    · exact Or.inl ((abs_nonneg _).trans (hK₁ 0))
    · exact Or.inr (hK₂ n)
  have h := modeBlockOp_conj_lower hc (k := 1 / 4) (fun n hn a b => by
    rw [modeBF_diagBlock, modeBF_diagBlock]
    have e1 := scDiskEntry_add_neg_lower hμ hT hb₁ hn
    have e2 := scDiskEntry_add_neg_lower hμ hT hb₂ hn
    have := Complex.normSq_nonneg a
    have := Complex.normSq_nonneg b
    nlinarith) hφ
  unfold scInnerDtN
  simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left]
  have hpi := Real.two_pi_pos
  nlinarith

/-! ### Coercivity on `C⊥` -/

/-- **`C⊥`-coercivity from the conjugation symmetry**: if `R = R_o + N` with `⟪R_o ψ, ψ⟫ ≥ 0`,
`⟪R Cφ, Cφ⟫ ≤ ⟪R φ, φ⟫`, and `2c ‖φ‖² ≤ ⟪Nφ, φ⟫ + ⟪N Cφ, Cφ⟫` on `C⊥`, then
`c ‖φ‖² ≤ ⟪R φ, φ⟫` on `C⊥`. -/
theorem perp_coercive_of_conj {R Ro N : TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace}
    (hR : R = Ro + N) (hRo : ∀ ψ, 0 ≤ ⟪Ro ψ, ψ⟫_ℝ)
    (hC : ∀ φ, ⟪R (traceConj φ), traceConj φ⟫_ℝ ≤ ⟪R φ, φ⟫_ℝ) {c : ℝ}
    (hN : ∀ φ, proj constFrame φ = 0 →
      2 * c * ‖φ‖ ^ 2 ≤ ⟪N φ, φ⟫_ℝ + ⟪N (traceConj φ), traceConj φ⟫_ℝ)
    (φ : TwoCircleTraceSpace) (hφ : proj constFrame φ = 0) : c * ‖φ‖ ^ 2 ≤ ⟪R φ, φ⟫_ℝ := by
  have h1 := hC φ
  have h2 := hN φ hφ
  have h3 := hRo φ
  have h4 := hRo (traceConj φ)
  rw [hR] at h1 ⊢
  simp only [ContinuousLinearMap.add_apply, inner_add_left] at h1 ⊢
  linarith

/-- The annulus case: `R = R_o + 2π A` gives `C⊥`-coercivity with `c = π/4` (`L ≥ 2`). -/
theorem perp_coercive_annulus {R Ro : TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace} {μ L : ℝ}
    (hμ : 0 < μ) (hL : 2 ≤ L) (hR : R = Ro + (2 * π) • annulusDtNOp 0 μ L)
    (hRo : ∀ ψ, 0 ≤ ⟪Ro ψ, ψ⟫_ℝ) (hC : ∀ φ, ⟪R (traceConj φ), traceConj φ⟫_ℝ ≤ ⟪R φ, φ⟫_ℝ)
    (φ : TwoCircleTraceSpace) (hφ : proj constFrame φ = 0) : π / 4 * ‖φ‖ ^ 2 ≤ ⟪R φ, φ⟫_ℝ := by
  refine perp_coercive_of_conj hR hRo hC (fun ψ hψ => ?_) φ hφ
  have h := annulus_conj_lower hμ hL hψ
  simp only [ContinuousLinearMap.smul_apply, real_inner_smul_left]
  have hpi := Real.two_pi_pos
  nlinarith

/-- The cap case: `R = R_o + scInnerDtN T μ b₁ b₂` gives `C⊥`-coercivity with `c = π/4`
(`T ≥ 1`, `b ≥ 0`). -/
theorem perp_coercive_cap {R Ro : TwoCircleTraceSpace →L[ℝ] TwoCircleTraceSpace} {μ T : ℝ}
    (hμ : 0 < μ) (hT : 1 ≤ T) {b₁ b₂ : ℤ → ℝ} (hb₁ : ∀ n, 0 ≤ b₁ n) (hb₂ : ∀ n, 0 ≤ b₂ n)
    (hR : R = Ro + scInnerDtN T μ b₁ b₂)
    (hRo : ∀ ψ, 0 ≤ ⟪Ro ψ, ψ⟫_ℝ) (hC : ∀ φ, ⟪R (traceConj φ), traceConj φ⟫_ℝ ≤ ⟪R φ, φ⟫_ℝ)
    (φ : TwoCircleTraceSpace) (hφ : proj constFrame φ = 0) : π / 4 * ‖φ‖ ^ 2 ≤ ⟪R φ, φ⟫_ℝ := by
  refine perp_coercive_of_conj hR hRo hC (fun ψ hψ => ?_) φ hφ
  have h := scInnerDtN_conj_lower hμ hT hb₁ hb₂ hψ
  nlinarith

/-! ### Form-level conjugation -/

section FormConj

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **A conjugation of a closed form on `TwoCircleTraceSpace`**: a map `C` of the form domain
preserving `q` and `‖ι ·‖` with `γ ∘ C = traceConj ∘ γ` (for the AtlasPort scalar forms,
`u ↦ ū`: `‖∂̄ū‖ = ‖∂u‖ = ‖∂̄u‖` by Stokes on the closed surface). -/
structure FormConj (F : ClosedForm V TwoCircleTraceSpace H) where
  C : V → V
  hq : ∀ u, F.q (C u) (C u) = F.q u u
  hι : ∀ u, ‖F.ι (C u)‖ = ‖F.ι u‖
  hγ : ∀ u, F.γ (C u) = traceConj (F.γ u)

/-- **`⟪R Cφ, Cφ⟫ ≤ ⟪R φ, φ⟫`** under a form-level conjugation (Dirichlet principle). -/
theorem FormConj.inner_R_traceConj_le {F : ClosedForm V TwoCircleTraceSpace H} (J : FormConj F)
    {t : ℝ} (ht : 0 < t) (φ : TwoCircleTraceSpace) :
    ⟪F.R t (traceConj φ), traceConj φ⟫_ℝ ≤ ⟪F.R t φ, φ⟫_ℝ := by
  have hw : (F.toFormData t ht).γ (J.C (F.E t φ)) = traceConj φ := by
    change F.γ (J.C (F.E t φ)) = _
    rw [J.hγ, F.γ_E ht]
  have h1 := CollarDtN.inner_dtn_le (F.toFormData t ht) (traceConj φ) hw
  rw [← F.R_of_pos ht] at h1
  refine h1.trans (le_of_eq ?_)
  rw [F.inner_R ht]
  change F.qt t (J.C (F.E t φ)) (J.C (F.E t φ)) = _
  rw [F.qt_apply, F.qt_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, J.hq, J.hι]

end FormConj

end ArithCoh.Jorgenson.JoLu.ScalarCoerc
