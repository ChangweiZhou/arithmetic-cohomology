module

public import RequestProject.Jorgenson.JoLu.ScalarCmpAnnulus

/-!
# R3e on `C⊥`, part 4: the `μ`-derivative of the twist-`0` annulus, off the constants

The scalar analogue of the annulus half of `Convergence.traceNorm_deriv_inner_sub_le`.

* `twEntryDeriv τ`, `twHalfCylDeriv τ`: the `μ`-derivatives of the annulus and half-cylinder
  blocks for **any twist** `τ` (`hasDerivAt_twAnnulusEntry`, `hasDerivAt_twHalfCylEntry`);
* `abs_perp_twEntryDeriv_le`: for twist `0` off the constants, `|∂μ entry| ≤ (9/2)/n²`
  (`κₙ, wₙ ≥ |n| ≥ 1`), uniformly in `μ > 0`;
* **`hasDerivAt_perpAnnulus`**: `μ ↦ modeBlockOp (perpEntry (annulusOpEntry 0 μ L))` is
  differentiable in operator norm with derivative `modeBlockOp (perpEntry (twEntryDeriv 0 μ L))`
  (the `n = 0` block, whose `μ`-derivative is not uniformly controlled, is never differentiated);
* **`compress_deriv_annulus`**: if `μ ↦ annulusDtNOp 0 μ L` is differentiable at `λ > 0`,
  `Q (∂μ annulusDtNOp 0 λ L) Q = modeBlockOp (perpEntry (twEntryDeriv 0 λ L))`;
* **`traceNorm_perp_annulusDeriv_sub_halfCyl_le`**: for `L ≥ 8`,
  `‖2π (modeBlockOp (perp ∂annulus) − modeBlockOp (perp ∂halfCyl))‖₁ ≤
    16π · 128 (1 + √(4μ)) e^{−L/8} e^{−√(4μ) L/4}` (the annulus part of `derivDecay`).
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real
open Set Filter Topology
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.Nuclear
open ArithCoh.Jorgenson.Gluing.Convergence ArithCoh.Jorgenson.Gluing.CapDtN
open ArithCoh.Jorgenson.JoLu.ScalarSchurOp

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.JoLu.ScalarCmp

/-! ### Twist-generic derivative entries -/

/-- `∂μ annulusOpEntry τ μ L = ¼ (∂κ annulusDtN)(κ, L) · (2/κ) / w_ν`, `ν = n + τ`. -/
def twEntryDeriv (τ μ L : ℝ) (i j : Fin 2) (n : ℤ) : ℝ :=
  1 / 4 * annulusDtNDeriv (collarKappa ((n : ℝ) + τ) μ) L i j *
    (2 / collarKappa ((n : ℝ) + τ) μ) / traceWeight ((n : ℝ) + τ)

/-- `∂μ halfCylEntry τ μ = ¼ δᵢⱼ (2/κ) / w_ν`. -/
def twHalfCylDeriv (τ μ : ℝ) (i j : Fin 2) (n : ℤ) : ℝ :=
  1 / 4 * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * (2 / collarKappa ((n : ℝ) + τ) μ) /
    traceWeight ((n : ℝ) + τ)

theorem hasDerivAt_twAnnulusEntry (τ : ℝ) {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (i j : Fin 2)
    (n : ℤ) :
    HasDerivAt (fun m => annulusOpEntry τ m L i j n) (twEntryDeriv τ μ L i j n) μ := by
  set ν : ℝ := (n : ℝ) + τ
  have hκ := hasDerivAt_collarKappa ν hμ
  have hpos := collarKappa_pos ν hμ
  have hA := (hasDerivAt_annulusDtN_entry (κ := collarKappa ν μ) (L := L) (by positivity) i j).comp
    μ hκ
  have h := ((hA.const_mul (1 / 4)).add_const
    (ν / 4 * (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j)).div_const (traceWeight ν)
  convert h using 1
  simp only [twEntryDeriv, ν]; ring

/-! ### Twist `0` off the constants -/

/-- `1/n²` off `n = 0`. -/
def scalarInvSq (n : ℤ) : ℝ := if n = 0 then 0 else 1 / (n : ℝ) ^ 2

theorem scalarInvSq_nonneg (n : ℤ) : 0 ≤ scalarInvSq n := by
  unfold scalarInvSq; split_ifs <;> positivity

theorem scalarInvSq_le_one (n : ℤ) : scalarInvSq n ≤ 1 := by
  unfold scalarInvSq
  split_ifs with h
  · norm_num
  · have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h
    rw [div_le_one (by positivity), ← sq_abs]
    nlinarith

theorem summable_scalarInvSq : Summable scalarInvSq := by
  have h := Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)
  refine Summable.of_nonneg_of_le scalarInvSq_nonneg (fun n => ?_) h
  unfold scalarInvSq
  split_ifs
  · positivity
  · exact le_rfl

theorem one_le_abs_of_ne {n : ℤ} (hn : n ≠ 0) : (1 : ℝ) ≤ |(n : ℝ)| := by
  rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn

theorem abs_le_collarKappa' (ν : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) : |ν| ≤ collarKappa ν μ := by
  rw [collarKappa, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)

/-- `1/(κₙ wₙ) ≤ 1/n²` for twist `0`, `n ≠ 0`. -/
theorem inv_kappa_weight_le_scalar {n : ℤ} (hn : n ≠ 0) {μ : ℝ} (hμ : 0 ≤ μ) :
    1 / (collarKappa ((n : ℝ) + 0) μ * traceWeight ((n : ℝ) + 0)) ≤ scalarInvSq n := by
  rw [add_zero, scalarInvSq, if_neg hn]
  have h1 := one_le_abs_of_ne hn
  have hκ := abs_le_collarKappa' (n : ℝ) hμ
  have hw : |(n : ℝ)| ≤ traceWeight (n : ℝ) := le_max_right _ _
  rw [← sq_abs]
  apply one_div_le_one_div_of_le (by positivity)
  rw [sq]
  exact mul_le_mul hκ hw (by linarith) (by linarith)

theorem perpEntry_apply_of_ne (c : Fin 2 → Fin 2 → ℤ → ℝ) {n : ℤ} (hn : n ≠ 0) (i j : Fin 2) :
    perpEntry c i j n = c i j n := by simp [perpEntry, hn]

theorem perpEntry_apply_zero (c : Fin 2 → Fin 2 → ℤ → ℝ) (i j : Fin 2) :
    perpEntry c i j 0 = 0 := by simp [perpEntry]

/-- `|∂μ annulus entry| ≤ (9/2)/n²` off the constants (twist `0`, `L ≥ 1`). -/
theorem abs_perp_twEntryDeriv_le {μ L : ℝ} (hμ : 0 < μ) (hL : 1 ≤ L) (i j : Fin 2) (n : ℤ) :
    |perpEntry (twEntryDeriv 0 μ L) i j n| ≤ 9 / 2 * scalarInvSq n := by
  by_cases hn : n = 0
  · subst hn; simp [perpEntry_apply_zero, scalarInvSq]
  rw [perpEntry_apply_of_ne _ hn]
  set ν : ℝ := (n : ℝ) + 0
  set κ := collarKappa ν μ
  have hκ : 0 < κ := collarKappa_pos ν hμ
  have hκ1 : 1 ≤ κ := by
    have := abs_le_collarKappa' ν hμ.le
    have h1 : 1 ≤ |ν| := by simp only [ν, add_zero]; exact one_le_abs_of_ne hn
    linarith
  have hx : 1 ≤ κ * L := by nlinarith
  have hD := abs_annulusDtNDeriv_le hκ hx i j
  have hw := traceWeight_pos ν
  have hinv := inv_kappa_weight_le_scalar hn hμ.le
  have e : |twEntryDeriv 0 μ L i j n| =
      1 / 2 * |annulusDtNDeriv κ L i j| * (1 / (κ * traceWeight ν)) :=
    abs_quarter_two_div hκ hw
  rw [e]
  have h0 : 0 ≤ 1 / (κ * traceWeight ν) := by positivity
  calc 1 / 2 * |annulusDtNDeriv κ L i j| * (1 / (κ * traceWeight ν))
      ≤ 1 / 2 * 9 * scalarInvSq n := by
        refine mul_le_mul (by linarith) hinv h0 (by norm_num)
    _ = 9 / 2 * scalarInvSq n := by ring

theorem abs_perp_twHalfCylDeriv_le {μ : ℝ} (hμ : 0 < μ) (i j : Fin 2) (n : ℤ) :
    |perpEntry (twHalfCylDeriv 0 μ) i j n| ≤ 1 / 2 * scalarInvSq n := by
  by_cases hn : n = 0
  · subst hn; simp [perpEntry_apply_zero, scalarInvSq]
  rw [perpEntry_apply_of_ne _ hn]
  set ν : ℝ := (n : ℝ) + 0
  set κ := collarKappa ν μ
  have hκ : 0 < κ := collarKappa_pos ν hμ
  have hw := traceWeight_pos ν
  have hinv := inv_kappa_weight_le_scalar hn hμ.le
  have e : |twHalfCylDeriv 0 μ i j n| =
      1 / 2 * |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| * (1 / (κ * traceWeight ν)) :=
    abs_quarter_two_div hκ hw
  rw [e]
  have h0 : 0 ≤ 1 / (κ * traceWeight ν) := by positivity
  have h1 := abs_one_matrix_le i j
  calc 1 / 2 * |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| * (1 / (κ * traceWeight ν))
      ≤ 1 / 2 * 1 * scalarInvSq n := by
        refine mul_le_mul (by linarith) hinv h0 (by norm_num)
    _ = 1 / 2 * scalarInvSq n := by ring

/-- **The differentiated annulus against the half-cylinder off the constants**:
`|∂annulus − ∂halfCyl| ≤ 32 κₙ e^{−κₙ L/2}` (twist `0`, `n ≠ 0`, `L ≥ 1`). -/
theorem abs_perp_twEntryDeriv_sub_le {μ L : ℝ} (hμ : 0 < μ) (hL : 1 ≤ L) (i j : Fin 2)
    (n : ℤ) :
    |perpEntry (twEntryDeriv 0 μ L) i j n - perpEntry (twHalfCylDeriv 0 μ) i j n| ≤
      32 * scalarModeTerm (L / 2) μ n := by
  by_cases hn : n = 0
  · subst hn; simp [perpEntry_apply_zero, scalarModeTerm]
  rw [perpEntry_apply_of_ne _ hn, perpEntry_apply_of_ne _ hn]
  set ν : ℝ := (n : ℝ) + 0
  set κ := collarKappa ν μ
  have hκ : 0 < κ := collarKappa_pos ν hμ
  have hκ1 : 1 ≤ κ := by
    have := abs_le_collarKappa' ν hμ.le
    have h1 : 1 ≤ |ν| := by simp only [ν, add_zero]; exact one_le_abs_of_ne hn
    linarith
  have hx : 1 ≤ κ * L := by nlinarith
  have hD := abs_annulusDtNDeriv_sub_le hκ hx i j
  have hw := traceWeight_pos ν
  have hw1 : 1 ≤ traceWeight ν := le_max_left _ _
  have hE := exp_neg_mul_one_add_two_mul_le (x := κ * L) (by linarith)
  have e : twEntryDeriv 0 μ L i j n - twHalfCylDeriv 0 μ i j n =
      1 / 2 * (annulusDtNDeriv κ L i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) /
        (κ * traceWeight ν) :=
    quarter_two_div_sub hκ hw
  have hmode : scalarModeTerm (L / 2) μ n = κ * Real.exp (-(κ * L / 2)) := by
    rw [scalarModeTerm, if_neg hn, show -(κ * L / 2) = -κ * (L / 2) by ring]
    simp only [κ, ν, add_zero]
  rw [e, hmode, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < κ * traceWeight ν),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), div_le_iff₀ (by positivity)]
  have hE2 : Real.exp (-(κ * L)) * (1 + 2 * (κ * L)) ≤ 4 * Real.exp (-(κ * L / 2)) := by
    simpa [div_eq_mul_inv] using hE
  have hep := Real.exp_pos (-(κ * L / 2))
  have h1 : 1 / 2 * |annulusDtNDeriv κ L i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤
      8 * Real.exp (-(κ * L / 2)) := by nlinarith
  have h2 : 8 * Real.exp (-(κ * L / 2)) ≤
      32 * (κ * Real.exp (-(κ * L / 2))) * (κ * traceWeight ν) := by
    have hkw : 1 ≤ κ * κ * traceWeight ν := by nlinarith
    nlinarith
  linarith

/-! ### The operator families -/

/-- **The `C⊥` part of the annulus family is differentiable in operator norm.** -/
theorem hasDerivAt_perpAnnulus {L lam : ℝ} (hL : 1 ≤ L) (hlam : 0 < lam) :
    HasDerivAt (fun μ => modeBlockOp (perpEntry (annulusOpEntry 0 μ L)))
      (modeBlockOp (perpEntry (twEntryDeriv 0 lam L))) lam := by
  have hL0 : 0 < L := by linarith
  refine hasDerivAt_modeBlockOp (c := fun μ => perpEntry (annulusOpEntry 0 μ L))
    (c' := fun μ => perpEntry (twEntryDeriv 0 μ L)) isOpen_Ioi (convex_Ioi 0) hlam
    (abs_perpEntry_le (fun i j n => abs_annulusOpEntry_le 0 hlam hL0 i j n)) ?_
    (summable_scalarInvSq.mul_left (9 / 2)) (fun y hy i j n => abs_perp_twEntryDeriv_le hy hL i j n)
  intro i j n y hy
  by_cases hn : n = 0
  · subst hn
    simp only [perpEntry_apply_zero]
    exact hasDerivAt_const _ _
  · simp only [perpEntry_apply_of_ne _ hn]
    exact hasDerivAt_twAnnulusEntry 0 hy hL0 i j n

/-- Differentiating a compression `Q f Q` (any `B`). -/
theorem hasDerivAt_compress {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (Q : B →L[ℝ] B) {f : ℝ → B →L[ℝ] B} {f' : B →L[ℝ] B} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y => Q * f y * Q) (Q * f' * Q) x := by
  have h1 := HasDerivAt.clm_comp hf (hasDerivAt_const x Q)
  have h2 := HasDerivAt.clm_comp (hasDerivAt_const x Q) h1
  simp only [ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero,
    zero_add] at h2
  exact h2

/-- `Q f′ Q = g′` when `Q f Q = g` near `x` (any `B`). -/
theorem compress_deriv_eq {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    (Q : B →L[ℝ] B) {f g : ℝ → B →L[ℝ] B} {g' : B →L[ℝ] B} {x : ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : HasDerivAt g g' x)
    (heq : ∀ᶠ y in 𝓝 x, Q * f y * Q = g y) : Q * deriv f x * Q = g' :=
  (hasDerivAt_compress Q hf.hasDerivAt).unique (hg.congr_of_eventuallyEq heq)

/-- **`Q (∂μ annulusDtNOp 0 λ L) Q = modeBlockOp (perpEntry (twEntryDeriv 0 λ L))`** whenever
the annulus family is differentiable at `λ > 0`. -/
theorem compress_deriv_annulus {L lam : ℝ} (hL : 1 ≤ L) (hlam : 0 < lam)
    (hd : DifferentiableAt ℝ (fun μ => annulusDtNOp 0 μ L) lam) :
    (1 - proj constFrame) * deriv (fun μ => annulusDtNOp 0 μ L) lam * (1 - proj constFrame) =
      modeBlockOp (perpEntry (twEntryDeriv 0 lam L)) := by
  have hL0 : 0 < L := by linarith
  refine compress_deriv_eq _ hd (hasDerivAt_perpAnnulus hL hlam) ?_
  filter_upwards [lt_mem_nhds hlam] with μ hμ
  rw [annulusDtNOp_eq_modeBlockOp,
    compress_modeBlockOp (fun i j n => abs_annulusOpEntry_le 0 hμ hL0 i j n)]

/-- **The annulus part of the `b`-component on `C⊥`**: for `L ≥ 8`, `μ > 0`,
`‖2π (modeBlockOp (perp ∂annulus) − modeBlockOp (perp ∂halfCyl))‖₁ ≤
  16π · 128 (1 + √(4μ)) e^{−L/8} e^{−√(4μ) L/4}`. -/
theorem traceNorm_perp_annulusDeriv_sub_halfCyl_le {μ L : ℝ} (hμ : 0 < μ) (hL : 8 ≤ L) :
    traceNorm ((2 * π) • modeBlockOp (perpEntry (twEntryDeriv 0 μ L)) -
        (2 * π) • modeBlockOp (perpEntry (twHalfCylDeriv 0 μ))) ≤
      16 * π * (128 * ((1 + Real.sqrt (4 * μ)) * Real.exp (-(L / 8)) *
        Real.exp (-(Real.sqrt (4 * μ) * L / 4)))) := by
  have hA : ∀ i j n, |perpEntry (twEntryDeriv 0 μ L) i j n| ≤ 9 / 2 := fun i j n =>
    (abs_perp_twEntryDeriv_le hμ (by linarith) i j n).trans (by
      have := scalarInvSq_le_one n; linarith)
  have hbd := abs_perp_twEntryDeriv_sub_le hμ (by linarith : (1 : ℝ) ≤ L)
  obtain ⟨hs, hsum⟩ := scalarMode_sum_le_decay (by linarith : (4 : ℝ) ≤ L / 2) hμ.le
  have hsd : ∀ i j, Summable fun n =>
      |perpEntry (twEntryDeriv 0 μ L) i j n - perpEntry (twHalfCylDeriv 0 μ) i j n| :=
    fun i j => Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (hbd i j) (hs.mul_left 32)
  rw [smul_sub_smul_of_eq (2 * π) (modeBlockOp_sub hA hsd), traceNorm_smul,
    abs_of_pos Real.two_pi_pos]
  obtain ⟨-, hT8⟩ := traceNorm_modeBlockOp_le_of_bound (hs.mul_left 32) (c := fun i j =>
    perpEntry (twEntryDeriv 0 μ L) i j - perpEntry (twHalfCylDeriv 0 μ) i j) hbd
  rw [tsum_mul_left] at hT8
  rw [show L / 2 / 4 = L / 8 by ring, show Real.sqrt (4 * μ) * (L / 2) / 2 =
    Real.sqrt (4 * μ) * L / 4 by ring] at hsum
  set c := (1 + Real.sqrt (4 * μ)) * Real.exp (-(L / 8)) *
    Real.exp (-(Real.sqrt (4 * μ) * L / 4))
  set t := traceNorm (modeBlockOp fun i j =>
    perpEntry (twEntryDeriv 0 μ L) i j - perpEntry (twHalfCylDeriv 0 μ) i j)
  have hpi := Real.two_pi_pos
  have ht : t ≤ 8 * (32 * (4 * c)) := by
    refine hT8.trans ?_
    have : 32 * ∑' n, scalarModeTerm (L / 2) μ n ≤ 32 * (4 * c) :=
      mul_le_mul_of_nonneg_left hsum (by norm_num)
    linarith
  calc 2 * π * t ≤ 2 * π * (8 * (32 * (4 * c))) := mul_le_mul_of_nonneg_left ht hpi.le
    _ = 16 * π * (128 * c) := by ring

end ArithCoh.Jorgenson.JoLu.ScalarCmp
