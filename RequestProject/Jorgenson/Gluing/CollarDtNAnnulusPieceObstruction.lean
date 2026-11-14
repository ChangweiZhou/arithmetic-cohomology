module

public import RequestProject.Jorgenson.Gluing.CollarDtNOperatorNormalization

/-!
# Obstruction: no closed form on the annulus has DtN `c • annulusDtNOp` (gluing route, B4b/B6)

**Result.** For every closed form `Fa : ClosedForm Va TwoCircleTraceSpace Ha` (any `Va`, `Ha`),
every `μ, L > 0` and every constant `c`, the attainment hypothesis of
`annulus_R_eq_smul_annulusDtNOp` fails (`not_annulus_attain`), and
`Fa.R μ ≠ c • annulusDtNOp τ μ L` (`annulus_R_ne_smul_annulusDtNOp`). Hence the hypotheses of
`annulus_R_eq_smul_annulusDtNOp` / `ClosedSplitting.R_eq_add_smul_annulusDtNOp` are
**unsatisfiable**: those theorems are vacuous.

**Why.** The DtN operator of *any* `FormData` is coercive on the boundary space
(`FormData.dtn_lower_bound`: `C ‖φ‖² ≤ ⟪R φ, φ⟫`, from coercivity of `a` and boundedness of
`γ`). But `annulusDtNOp` is **not** coercive on `TwoCircleTraceSpace` (`not_coercive_annulusModeQuad`):
for the trace `φₙ = (0, √wₙ δₙ)` (mode value `1` in mode `n` on the second circle,
`‖φₙ‖² = wₙ = max 1 |n+τ| ≥ 1`) the form is the `(1,1)` entry of the block,

  `annulusModeQuad φₙ = ¼ κ coth(κL) − ν/4 ≤ (2μ + L⁻²) / (4ν)`,   `ν = n + τ → ∞`

(`annulusModeQuad_testTrace`, `spinAnnulusBlock_one_one_le`): the profile `e^{κ(s−L)}` is almost
anti-holomorphic-free (`g' − νg ≈ 0`) for large positive `ν`, so its ∂̄-energy on the annulus
is tiny while its `H^{1/2}` trace norm is `≥ 1`. The boundary twist term `(ν/4) diag(1, −1)`
of `spinAnnulusBlock` is what destroys coercivity; it cancels only against the outside piece.

**Consequence for the gluing route.** The annulus piece of a `ClosedSplitting` (or
`FormSplitting`) of `twoCircleClosedForm` whose form is the restricted ∂̄-energy (and whose
`ι` is the `L²` restriction, as forced by `ι_split`) cannot exist with trace space
`TwoCircleTraceSpace`: by the above, the restricted ∂̄-energy plus `L²` mass does not control the
`H^{1/2}` trace on the annulus, i.e. either `γ` is unbounded or `qt` is not coercive. See the
report for the two repairs (move the twist term to the outside piece, or weaken `FormData`
coercivity to `ker γ`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.Krein

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

/-! ### The `(1,1)` entry of the annulus block tends to `0` -/

/-- `0 ≤ κ ≤ κ (1 + e) / (1 - e)` and `κ (1+e)/(1-e) ≤ κ + 1/(κ L²)`, `e = exp(-2κL)`. -/
theorem annulusDtN_one_one_bounds {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    κ ≤ annulusDtN κ L 1 1 ∧ annulusDtN κ L 1 1 ≤ κ + 1 / (κ * L ^ 2) := by
  have he : annulusDtN κ L 1 1 = κ * (1 + Real.exp (-2 * κ * L)) / (1 - Real.exp (-2 * κ * L)) := by
    simp [annulusDtN]
  rw [he]
  set e := Real.exp (-2 * κ * L) with he_def
  have e0 : 0 < e := Real.exp_pos _
  have e1 : e < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hd : 0 < 1 - e := by linarith
  -- `1 + 2κ²L² ≤ exp(2κL)`, i.e. `e (1 + 2κ²L²) ≤ 1`
  have hq := Real.quadratic_le_exp_of_nonneg (x := 2 * κ * L) (by positivity)
  have hprod : e * Real.exp (2 * κ * L) = 1 := by
    rw [he_def, ← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hkey : e * (1 + 2 * κ ^ 2 * L ^ 2) ≤ 1 := by
    have : e * (1 + 2 * κ * L + (2 * κ * L) ^ 2 / 2) ≤ e * Real.exp (2 * κ * L) :=
      mul_le_mul_of_nonneg_left hq e0.le
    rw [hprod] at this
    nlinarith [mul_pos (mul_pos e0 hκ) hL]
  constructor
  · rw [le_div_iff₀ hd]; nlinarith
  · rw [div_le_iff₀ hd]
    have hκL : 0 < κ * L ^ 2 := by positivity
    have : κ * (1 + e) = κ * (1 - e) + 2 * κ * e := by ring
    rw [this]
    have h2 : 2 * κ * e ≤ 1 / (κ * L ^ 2) * (1 - e) := by
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hκL]
      nlinarith
    nlinarith

/-- **The `(1,1)` entry of the spin annulus block is small for large positive `ν`**:
`0 ≤ spinAnnulusBlock ν μ L 1 1 ≤ (2μ + L⁻²)/(4ν)` for `ν > 0`. -/
theorem spinAnnulusBlock_one_one_le {ν μ L : ℝ} (hν : 0 < ν) (hμ : 0 < μ) (hL : 0 < L) :
    0 ≤ spinAnnulusBlock ν μ L 1 1 ∧
      spinAnnulusBlock ν μ L 1 1 ≤ (2 * μ + 1 / L ^ 2) / (4 * ν) := by
  have hκ := collarKappa_pos ν hμ
  have hsq := collarKappa_sq ν hμ.le
  set κ := collarKappa ν μ
  have hνκ : ν ≤ κ := by nlinarith
  have hb := annulusDtN_one_one_bounds hκ hL
  have he : spinAnnulusBlock ν μ L 1 1 = 1 / 4 * annulusDtN κ L 1 1 - ν / 4 := by
    simp [spinAnnulusBlock, κ]; ring
  rw [he]
  refine ⟨by linarith [hb.1], ?_⟩
  -- `κ - ν = 4μ/(κ+ν) ≤ 2μ/ν` and `1/(κL²) ≤ 1/(νL²)`
  have h1 : κ - ν ≤ 2 * μ / ν := by
    rw [le_div_iff₀ hν]; nlinarith
  have h2 : 1 / (κ * L ^ 2) ≤ 1 / (ν * L ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg L, pow_pos hL 2])
  have h3 : 2 * μ / ν + 1 / (ν * L ^ 2) = (2 * μ + 1 / L ^ 2) / ν := by
    field_simp
  have : 1 / 4 * annulusDtN κ L 1 1 - ν / 4 ≤ 1 / 4 * ((2 * μ + 1 / L ^ 2) / ν) := by
    nlinarith [hb.2]
  calc _ ≤ 1 / 4 * ((2 * μ + 1 / L ^ 2) / ν) := this
    _ = _ := by field_simp

/-! ### The test traces -/

/-- The test trace `φₙ = (0, √wₙ δₙ)`: mode value `1` in mode `n` on the second circle. -/
def testTrace (τ : ℝ) (n : ℤ) : TwoCircleTraceSpace :=
  WithLp.toLp 2 (0, Realify.up (lp.single 2 n (Real.sqrt (traceWeight (n + τ)) : ℂ)))

theorem testTrace_fst (τ : ℝ) (n : ℤ) : (testTrace τ n).fst = 0 := rfl

theorem testTrace_snd (τ : ℝ) (n : ℤ) :
    (testTrace τ n).snd = Realify.up (lp.single 2 n (Real.sqrt (traceWeight (n + τ)) : ℂ)) := rfl

theorem norm_sq_testTrace (τ : ℝ) (n : ℤ) : ‖testTrace τ n‖ ^ 2 = traceWeight (n + τ) := by
  rw [WithLp.prod_norm_sq_eq_of_L2, testTrace_fst, testTrace_snd]
  rw [norm_zero, zero_pow two_ne_zero, zero_add, Realify.norm_up, lp.norm_single (by norm_num), Complex.norm_real, Real.norm_eq_abs,
    sq_abs, Real.sq_sqrt (traceWeight_pos _).le]

theorem modeValue_testTrace_snd (τ : ℝ) (n m : ℤ) :
    modeValue τ (Realify.down (testTrace τ n).snd) m = if m = n then 1 else 0 := by
  rw [testTrace_snd, Realify.down_up, modeValue, lp.single_apply]
  split_ifs with h
  · subst h
    simp only [Pi.single_eq_same]
    have : (Real.sqrt (traceWeight (m + τ)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (traceWeight_pos _)).ne'
    field_simp
  · rw [Pi.single_eq_of_ne h, zero_div]

theorem modeValue_testTrace_fst (τ : ℝ) (n m : ℤ) :
    modeValue τ (Realify.down (testTrace τ n).fst) m = 0 := by
  rw [testTrace_fst]
  change modeValue τ 0 m = 0
  simp [modeValue]

/-- **The annulus form of the test trace is the `(1,1)` block entry.** -/
theorem annulusModeQuad_testTrace (τ μ L : ℝ) (n : ℤ) :
    annulusModeQuad τ μ L (testTrace τ n) = spinAnnulusBlock (n + τ) μ L 1 1 := by
  rw [annulusModeQuad, tsum_eq_single n]
  · rw [modeValue_testTrace_fst, modeValue_testTrace_snd, if_pos rfl]
    simp only [Complex.zero_re, Complex.zero_im, Complex.one_re, Complex.one_im, quad]
    ring
  · intro m hm
    rw [modeValue_testTrace_fst, modeValue_testTrace_snd, if_neg hm]
    simp only [Complex.zero_re, Complex.zero_im, quad]
    ring

/-- **No multiple of `annulusModeQuad` is coercive on `TwoCircleTraceSpace`** (`μ, L > 0`, any
`c`): tested on `testTrace τ n`, `n + τ → ∞`. -/
theorem not_coercive_smul_annulusModeQuad (τ : ℝ) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (c : ℝ) :
    ¬ ∃ m : ℝ, 0 < m ∧ ∀ φ, m * ‖φ‖ ^ 2 ≤ c * annulusModeQuad τ μ L φ := by
  rintro ⟨m, hm, h⟩
  set K := |c| * ((2 * μ + 1 / L ^ 2) / 4) with hK
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨n, hn⟩ : ∃ n : ℤ, max 1 (K / m + 1) ≤ (n : ℝ) + τ :=
    ⟨⌈max 1 (K / m + 1) - τ⌉, by linarith [Int.le_ceil (max 1 (K / m + 1) - τ)]⟩
  set ν := (n : ℝ) + τ
  have hν1 : 1 ≤ ν := le_trans (le_max_left _ _) hn
  have hνK : K / m + 1 ≤ ν := le_trans (le_max_right _ _) hn
  have hν0 : 0 < ν := by linarith
  have hw : traceWeight ν = ν := by
    rw [traceWeight, abs_of_pos hν0]; exact max_eq_right hν1
  have h1 := h (testTrace τ n)
  rw [norm_sq_testTrace, annulusModeQuad_testTrace] at h1
  obtain ⟨h0, h2⟩ := spinAnnulusBlock_one_one_le hν0 hμ hL
  change m * traceWeight ν ≤ c * spinAnnulusBlock ν μ L 1 1 at h1
  rw [hw] at h1
  have h3 : |c| * ((2 * μ + 1 / L ^ 2) / (4 * ν)) = K / ν := by rw [hK]; field_simp
  have hc : c * spinAnnulusBlock ν μ L 1 1 ≤ K / ν := by
    rw [← h3]
    calc c * spinAnnulusBlock ν μ L 1 1 ≤ |c| * spinAnnulusBlock ν μ L 1 1 :=
          mul_le_mul_of_nonneg_right (le_abs_self c) h0
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  have h4 : m * ν * ν ≤ K := by
    have := le_trans h1 hc
    rwa [le_div_iff₀ hν0] at this
  have h5 : K < m * ν := by
    have := mul_le_mul_of_nonneg_left hνK hm.le
    rw [mul_add, mul_div_cancel₀ _ hm.ne'] at this
    linarith
  nlinarith

/-- **`annulusModeQuad` (hence `annulusDtNOp`) is not coercive on `TwoCircleTraceSpace`.** -/
theorem not_coercive_annulusModeQuad (τ : ℝ) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) :
    ¬ ∃ m : ℝ, 0 < m ∧ ∀ φ, m * ‖φ‖ ^ 2 ≤ annulusModeQuad τ μ L φ := by
  have := not_coercive_smul_annulusModeQuad τ hμ hL 1
  simpa only [one_mul] using this

/-! ### The obstruction -/

section Obstruction

variable {Va Ha : Type*}
  [NormedAddCommGroup Va] [InnerProductSpace ℝ Va] [CompleteSpace Va]
  [NormedAddCommGroup Ha] [InnerProductSpace ℝ Ha] [CompleteSpace Ha]

/-- **The DtN operator of a closed form is coercive** (at every `λ > 0`). -/
theorem _root_.ArithCoh.Jorgenson.Gluing.Krein.ClosedForm.R_lower_bound {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [CompleteSpace B] (F : ClosedForm Va B Ha) {t : ℝ} (ht : 0 < t) :
    ∃ C, 0 < C ∧ ∀ φ, C * ‖φ‖ ^ 2 ≤ ⟪F.R t φ, φ⟫_ℝ := by
  rw [F.R_of_pos ht]; exact (F.toFormData t ht).dtn_lower_bound

/-- **The attainment hypothesis of `annulus_R_eq_smul_annulusDtNOp` is unsatisfiable**, for
every closed form on every annulus space and every constant `c`, even in the weak form
`qt μ w w ≤ c · annulusModeQuad φ`. -/
theorem not_annulus_attain (Fa : ClosedForm Va TwoCircleTraceSpace Ha) (τ : ℝ) {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (c : ℝ) :
    ¬ ∀ φ, ∃ w : Va, Fa.γ w = φ ∧ Fa.qt μ w w ≤ c * annulusModeQuad τ μ L φ := by
  intro hatt
  obtain ⟨C, hC, hb⟩ := Fa.R_lower_bound hμ
  refine not_coercive_smul_annulusModeQuad τ hμ hL c ⟨C, hC, fun φ => ?_⟩
  obtain ⟨w, hw, he⟩ := hatt φ
  have h1 : ⟪Fa.R μ φ, φ⟫_ℝ ≤ Fa.qt μ w w := by
    rw [Fa.R_of_pos hμ]; exact inner_dtn_le (Fa.toFormData μ hμ) φ hw
  exact le_trans (hb φ) (le_trans h1 he)

/-- **No closed form on any annulus space has DtN `c • annulusDtNOp`** (`μ, L > 0`, any `c`). -/
theorem annulus_R_ne_smul_annulusDtNOp (Fa : ClosedForm Va TwoCircleTraceSpace Ha) (τ : ℝ)
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (c : ℝ) : Fa.R μ ≠ c • annulusDtNOp τ μ L := by
  intro h
  refine not_annulus_attain Fa τ hμ hL c fun φ => ⟨Fa.E μ φ, Fa.γ_E hμ φ, le_of_eq ?_⟩
  rw [← Fa.inner_R hμ, h, ContinuousLinearMap.smul_apply, real_inner_smul_left,
    inner_annulusDtNOp_self τ hμ hL]

/-- **The hypotheses of `annulus_R_eq_smul_annulusDtNOp` are contradictory**: that theorem
(and `ClosedSplitting.R_eq_add_smul_annulusDtNOp`) is vacuous. -/
theorem annulus_dirichlet_hyps_false (Fa : ClosedForm Va TwoCircleTraceSpace Ha) (τ : ℝ)
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (c : ℝ)
    (hatt : ∀ φ, ∃ w : Va, Fa.γ w = φ ∧ Fa.qt μ w w = c * annulusModeQuad τ μ L φ) : False :=
  not_annulus_attain Fa τ hμ hL c fun φ =>
    let ⟨w, hw, he⟩ := hatt φ; ⟨w, hw, he.le⟩

/-- **The same at the level of `FormData`** (the pieces of a `FormSplitting`): no `FormData`
on any annulus space has DtN `c • annulusDtNOp` (`μ, L > 0`, any `c`). -/
theorem formData_dtn_ne_smul_annulusDtNOp (Sa : FormData Va TwoCircleTraceSpace Ha) (τ : ℝ)
    {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (c : ℝ) : Sa.dtn ≠ c • annulusDtNOp τ μ L := by
  intro h
  obtain ⟨C, hC, hb⟩ := Sa.dtn_lower_bound
  refine not_coercive_smul_annulusModeQuad τ hμ hL c ⟨C, hC, fun φ => ?_⟩
  have := hb φ
  rwa [h, ContinuousLinearMap.smul_apply, real_inner_smul_left,
    inner_annulusDtNOp_self τ hμ hL] at this

end Obstruction

end ArithCoh.Jorgenson.Gluing.CollarDtN
