module

public import RequestProject.Jorgenson.Gluing.CapDtNOperator
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.PSeries

/-!
# T6, `b`-component, part 2: `μ`-derivatives of the mode entries

Explicit derivatives in the spectral parameter `μ` of the per-mode entries entering the fibre
inner piece `N_f = 2π annulusDtNOp ½ μ L`, the half-cylinder reference
`modeBlockOp (halfCylEntry ½ μ)` and the cap inner piece `capInnerDtN T μ (b₁ μ) (b₂ μ)`, with
the bounds needed for differentiation (summable, uniformly in `μ > 0`) and for the comparison
(exponentially small differences).

* `hasDerivAt_collarKappa`: `∂μ κ = 2/κ`, `κ = √(ν² + 4μ)`;
* `adiag κ L = κ coth κL`, `aoff κ L = −κ csch κL` (the entries of `annulusDtN κ L`), their
  `κ`-derivatives `adiagDeriv`, `aoffDeriv` (`hasDerivAt_adiag`, `hasDerivAt_aoff`) and the bounds
  `|adiag′ − 1| ≤ 4 e^{−κL}(1 + 2κL)`, `|aoff′| ≤ 4 e^{−κL}(1 + 2κL)` for `κL ≥ 1`;
* `annulusEntryDeriv μ L`, `halfCylEntryDeriv μ`: the `μ`-derivatives of `annulusOpEntry ½ μ L`
  and `halfCylEntry ½ μ` (`hasDerivAt_annulusOpEntry`, `hasDerivAt_halfCylEntry`), bounded by
  `(9/2)/ν²` (`nsInvSq`, summable over `ℤ`), and
  **`abs_annulusEntryDeriv_sub_halfCyl_le`**: `|∂μ(annulus − half-cylinder)| ≤ 32 κ e^{−κL/2}`;
* the cap: `capDtN κ T b = κ − 2κ r/(1 + r)`, `r = e^{−2κT}(κ − b)/(κ + b)`; along a curve
  `μ ↦ (κ(μ), b(μ))` with `κ′ = 2/κ` and a Robin datum `b ≥ 0` with `|b′| ≤ D κ`:
  **`hasDerivAt_capDtN_curve`** and **`abs_capDtN_curve_deriv_sub_le`**:
  `|∂μ capDtN − 2/κ| ≤ (192 + 16 D) κ e^{−κT}` for `T ≥ 1`.
-/

@[expose] public noncomputable section

open Set Filter Topology Real
open ArithCoh.Jorgenson.Gluing.KreinAtlas
open ArithCoh.Jorgenson.Gluing.CollarDtN

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.Convergence

/-! ### The NS inverse-square majorant -/

/-- `1/ν²`, `ν = n + ½`. -/
def nsInvSq (n : ℤ) : ℝ := 1 / ((n : ℝ) + 1 / 2) ^ 2

theorem nsInvSq_nonneg (n : ℤ) : 0 ≤ nsInvSq n := by unfold nsInvSq; positivity

theorem summable_nsInvSq : Summable nsInvSq := by
  have h0 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
  have hle : ∀ n : ℕ, 1 / ((n : ℝ) + 1 / 2) ^ 2 ≤ 4 * (1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    intro n
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    push_cast
    rw [div_le_iff₀ (by positivity)]
    field_simp
    nlinarith
  refine Summable.of_nat_of_neg_add_one ?_ ?_
  · exact Summable.of_nonneg_of_le (fun n => nsInvSq_nonneg _) (fun n => by
      simpa [nsInvSq] using hle n) (h0.mul_left 4)
  · refine Summable.of_nonneg_of_le (fun n => nsInvSq_nonneg _) (fun n => ?_) (h0.mul_left 4)
    have e : nsInvSq (-((n : ℤ) + 1)) = 1 / ((n : ℝ) + 1 / 2) ^ 2 := by
      simp only [nsInvSq]; push_cast; ring
    rw [e]; exact hle n

theorem abs_le_collarKappa (ν : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) : |ν| ≤ collarKappa ν μ := by
  rw [collarKappa, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

/-- `1/(κ_ν w_ν) ≤ 1/ν²` for NS modes. -/
theorem inv_kappa_weight_le (n : ℤ) {μ : ℝ} (hμ : 0 ≤ μ) :
    1 / (collarKappa ((n : ℝ) + 1 / 2) μ * traceWeight ((n : ℝ) + 1 / 2)) ≤ nsInvSq n := by
  have hν := half_le_abs_int_add_half n
  have hκ := abs_le_collarKappa ((n : ℝ) + 1 / 2) hμ
  have hw : |(n : ℝ) + 1 / 2| ≤ traceWeight ((n : ℝ) + 1 / 2) := le_max_right _ _
  have hpos : 0 < |(n : ℝ) + 1 / 2| := by linarith
  unfold nsInvSq
  rw [← sq_abs]
  apply one_div_le_one_div_of_le (by positivity)
  rw [sq]
  exact mul_le_mul hκ hw hpos.le (by linarith)

/-! ### `∂μ κ = 2/κ` -/

theorem hasDerivAt_collarKappa (ν : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    HasDerivAt (fun m => collarKappa ν m) (2 / collarKappa ν μ) μ := by
  have h1 : HasDerivAt (fun m : ℝ => ν ^ 2 + 4 * m) 4 μ := by
    simpa using ((hasDerivAt_id μ).const_mul 4).const_add (ν ^ 2)
  have h2 := h1.sqrt (by positivity)
  unfold collarKappa
  convert h2 using 1
  ring

/-! ### The annulus entries as functions of `κ` -/

/-- `κ coth κL`. -/
def adiag (κ L : ℝ) : ℝ := κ * (1 + Real.exp (-2 * κ * L)) / (1 - Real.exp (-2 * κ * L))

/-- `−κ csch κL`. -/
def aoff (κ L : ℝ) : ℝ := -(2 * κ * Real.exp (-κ * L)) / (1 - Real.exp (-2 * κ * L))

/-- `∂κ (κ coth κL)`. -/
def adiagDeriv (κ L : ℝ) : ℝ :=
  ((1 - Real.exp (-2 * κ * L) ^ 2) - 4 * κ * L * Real.exp (-2 * κ * L)) /
    (1 - Real.exp (-2 * κ * L)) ^ 2

/-- `∂κ (−κ csch κL)`. -/
def aoffDeriv (κ L : ℝ) : ℝ :=
  2 * Real.exp (-κ * L) * ((κ * L - 1) * (1 - Real.exp (-2 * κ * L)) +
    2 * κ * L * Real.exp (-2 * κ * L)) / (1 - Real.exp (-2 * κ * L)) ^ 2

theorem annulusDtN_eq (κ L : ℝ) :
    annulusDtN κ L = !![adiag κ L, aoff κ L; aoff κ L, adiag κ L] := rfl

/-- The derivative matrix `∂κ annulusDtN κ L`. -/
def annulusDtNDeriv (κ L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![adiagDeriv κ L, aoffDeriv κ L; aoffDeriv κ L, adiagDeriv κ L]

theorem one_sub_exp_ne {κ L : ℝ} (hκL : 0 < κ * L) : 1 - Real.exp (-2 * κ * L) ≠ 0 := by
  have : Real.exp (-2 * κ * L) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  linarith

theorem hasDerivAt_adiag {κ L : ℝ} (hκL : 0 < κ * L) :
    HasDerivAt (fun k => adiag k L) (adiagDeriv κ L) κ := by
  have h1 : HasDerivAt (fun k : ℝ => -2 * k * L) (-2 * L) κ := by
    simpa using ((hasDerivAt_id κ).const_mul (-2)).mul_const L
  have hQ := h1.exp
  have hN := (hasDerivAt_id κ).mul (hQ.const_add 1)
  have hD := hQ.const_sub 1
  have h := hN.div hD (one_sub_exp_ne hκL)
  have hd := one_sub_exp_ne hκL
  unfold adiag adiagDeriv
  convert h using 1
  simp only [id, Pi.mul_apply]
  field_simp
  ring

theorem hasDerivAt_aoff {κ L : ℝ} (hκL : 0 < κ * L) :
    HasDerivAt (fun k => aoff k L) (aoffDeriv κ L) κ := by
  have h1 : HasDerivAt (fun k : ℝ => -2 * k * L) (-2 * L) κ := by
    simpa using ((hasDerivAt_id κ).const_mul (-2)).mul_const L
  have h2 : HasDerivAt (fun k : ℝ => -k * L) (-L) κ := by
    simpa using ((hasDerivAt_id κ).neg).mul_const L
  have hQ := h1.exp
  have hE := h2.exp
  have hN := (((hasDerivAt_id κ).const_mul 2).mul hE).neg
  have hD := hQ.const_sub 1
  have h := hN.div hD (one_sub_exp_ne hκL)
  have hd := one_sub_exp_ne hκL
  unfold aoff aoffDeriv
  convert h using 1
  simp only [id, Pi.mul_apply, Pi.neg_apply]
  field_simp
  ring

theorem hasDerivAt_annulusDtN_entry {κ L : ℝ} (hκL : 0 < κ * L) (i j : Fin 2) :
    HasDerivAt (fun k => annulusDtN k L i j) (annulusDtNDeriv κ L i j) κ := by
  fin_cases i <;> fin_cases j
  · exact hasDerivAt_adiag hκL
  · exact hasDerivAt_aoff hκL
  · exact hasDerivAt_aoff hκL
  · exact hasDerivAt_adiag hκL

/-! ### Bounds on the `κ`-derivatives -/

theorem exp_neg_mul_one_add_two_mul_le {x : ℝ} (_hx : 0 ≤ x) :
    Real.exp (-x) * (1 + 2 * x) ≤ 4 * Real.exp (-(x / 2)) := by
  have h1 : 1 + 2 * x ≤ 4 * Real.exp (x / 2) := by
    have := Real.add_one_le_exp (x / 2); linarith
  have h2 : Real.exp (-x) * Real.exp (x / 2) = Real.exp (-(x / 2)) := by
    rw [← Real.exp_add]; ring_nf
  calc Real.exp (-x) * (1 + 2 * x) ≤ Real.exp (-x) * (4 * Real.exp (x / 2)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 4 * Real.exp (-(x / 2)) := by rw [← h2]; ring

theorem exp_neg_mul_one_add_two_mul_le_two {x : ℝ} (_hx : 0 ≤ x) :
    Real.exp (-x) * (1 + 2 * x) ≤ 2 := by
  have h1 : 1 + 2 * x ≤ 2 * Real.exp x := by
    have := Real.add_one_le_exp x; linarith
  have h2 : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  calc Real.exp (-x) * (1 + 2 * x) ≤ Real.exp (-x) * (2 * Real.exp x) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = 2 := by rw [show Real.exp (-x) * (2 * Real.exp x) = 2 * (Real.exp (-x) * Real.exp x) by
          ring, h2, mul_one]

theorem abs_adiagDeriv_sub_one_le {κ L : ℝ} (_hκ : 0 < κ) (hx : 1 ≤ κ * L) :
    |adiagDeriv κ L - 1| ≤ 4 * (Real.exp (-(κ * L)) * (1 + 2 * (κ * L))) := by
  set E := Real.exp (-(κ * L)) with hEdef
  have hQ : Real.exp (-2 * κ * L) = E ^ 2 := by
    rw [hEdef, sq, ← Real.exp_add]; ring_nf
  have hE0 : 0 < E := Real.exp_pos _
  have hE : E ≤ 1 / 2 := exp_neg_le_half hx
  set x := κ * L
  have hd : 0 < 1 - E ^ 2 := by nlinarith
  have e : adiagDeriv κ L - 1 = 2 * E ^ 2 * ((1 - E ^ 2) - 2 * x) / (1 - E ^ 2) ^ 2 := by
    unfold adiagDeriv; rw [hQ]; field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 - E ^ 2) ^ 2), div_le_iff₀ (by positivity)]
  have h1 : |2 * E ^ 2 * ((1 - E ^ 2) - 2 * x)| ≤ 2 * E ^ 2 * (1 + 2 * x) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * E ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [abs_le]; constructor <;> nlinarith
  have h2 : E / 2 ≤ (1 - E ^ 2) ^ 2 := by nlinarith
  have hx0 : 0 ≤ 1 + 2 * x := by linarith
  calc |2 * E ^ 2 * ((1 - E ^ 2) - 2 * x)| ≤ 2 * E ^ 2 * (1 + 2 * x) := h1
    _ = 4 * (E * (1 + 2 * x)) * (E / 2) := by ring
    _ ≤ 4 * (E * (1 + 2 * x)) * (1 - E ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

theorem abs_aoffDeriv_le {κ L : ℝ} (_hκ : 0 < κ) (hx : 1 ≤ κ * L) :
    |aoffDeriv κ L| ≤ 4 * (Real.exp (-(κ * L)) * (1 + 2 * (κ * L))) := by
  set E := Real.exp (-(κ * L)) with hEdef
  have hQ : Real.exp (-2 * κ * L) = E ^ 2 := by
    rw [hEdef, sq, ← Real.exp_add]; ring_nf
  have hE1 : Real.exp (-κ * L) = E := by rw [hEdef]; ring_nf
  have hE0 : 0 < E := Real.exp_pos _
  have hE : E ≤ 1 / 2 := exp_neg_le_half hx
  set x := κ * L
  have hd : 0 < 1 - E ^ 2 := by nlinarith
  have e : aoffDeriv κ L = 2 * E * ((x - 1) * (1 - E ^ 2) + 2 * x * E ^ 2) / (1 - E ^ 2) ^ 2 := by
    unfold aoffDeriv; rw [hQ, hE1]; simp only [x]; ring
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (1 - E ^ 2) ^ 2), div_le_iff₀ (by positivity)]
  have h1 : |2 * E * ((x - 1) * (1 - E ^ 2) + 2 * x * E ^ 2)| ≤ 2 * E * (1 + 3 / 2 * x) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * E)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hE2 : E ^ 2 ≤ 1 / 4 := by nlinarith
    have hx1 : 0 ≤ 1 + x := by linarith
    have h3 := mul_le_mul_of_nonneg_right hE2 hx1
    have h4 : 0 ≤ E ^ 2 * (1 + x) := by positivity
    rw [abs_le]; constructor <;> nlinarith
  have h2 : 9 / 16 ≤ (1 - E ^ 2) ^ 2 := by
    have hE2 : E ^ 2 ≤ 1 / 4 := by nlinarith
    have h3 : 3 / 4 ≤ 1 - E ^ 2 := by linarith
    nlinarith
  have hx0 : 0 ≤ x := by linarith
  calc |2 * E * ((x - 1) * (1 - E ^ 2) + 2 * x * E ^ 2)| ≤ 2 * E * (1 + 3 / 2 * x) := h1
    _ ≤ 4 * (E * (1 + 2 * x)) * (9 / 16) := by nlinarith
    _ ≤ 4 * (E * (1 + 2 * x)) * (1 - E ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

theorem abs_annulusDtNDeriv_sub_le {κ L : ℝ} (hκ : 0 < κ) (hx : 1 ≤ κ * L) (i j : Fin 2) :
    |annulusDtNDeriv κ L i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤
      4 * (Real.exp (-(κ * L)) * (1 + 2 * (κ * L))) := by
  fin_cases i <;> fin_cases j
  · simpa [annulusDtNDeriv] using abs_adiagDeriv_sub_one_le hκ hx
  · simpa [annulusDtNDeriv] using abs_aoffDeriv_le hκ hx
  · simpa [annulusDtNDeriv] using abs_aoffDeriv_le hκ hx
  · simpa [annulusDtNDeriv] using abs_adiagDeriv_sub_one_le hκ hx

theorem abs_annulusDtNDeriv_le {κ L : ℝ} (hκ : 0 < κ) (hx : 1 ≤ κ * L) (i j : Fin 2) :
    |annulusDtNDeriv κ L i j| ≤ 9 := by
  have h := abs_annulusDtNDeriv_sub_le hκ hx i j
  have h2 := exp_neg_mul_one_add_two_mul_le_two (x := κ * L) (by linarith)
  have h1 : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
    fin_cases i <;> fin_cases j <;> simp
  calc |annulusDtNDeriv κ L i j| = |(annulusDtNDeriv κ L i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
        + (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| := by ring_nf
    _ ≤ _ := abs_add_le _ _
    _ ≤ 4 * 2 + 1 := by nlinarith
    _ = 9 := by norm_num

/-! ### The `μ`-derivatives of the annulus and half-cylinder entries -/

/-- `∂μ annulusOpEntry ½ μ L = ¼ (∂κ annulusDtN)(κ, L) · (2/κ) / w_ν`. -/
def annulusEntryDeriv (μ L : ℝ) (i j : Fin 2) (n : ℤ) : ℝ :=
  1 / 4 * annulusDtNDeriv (collarKappa ((n : ℝ) + 1 / 2) μ) L i j *
    (2 / collarKappa ((n : ℝ) + 1 / 2) μ) / traceWeight ((n : ℝ) + 1 / 2)

/-- `∂μ halfCylEntry ½ μ = ¼ δᵢⱼ (2/κ) / w_ν`. -/
def halfCylEntryDeriv (μ : ℝ) (i j : Fin 2) (n : ℤ) : ℝ :=
  1 / 4 * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j * (2 / collarKappa ((n : ℝ) + 1 / 2) μ) /
    traceWeight ((n : ℝ) + 1 / 2)

theorem half_le_collarKappa (n : ℤ) {μ : ℝ} (hμ : 0 ≤ μ) :
    1 / 2 ≤ collarKappa ((n : ℝ) + 1 / 2) μ := by
  have h := half_le_nsKappa n (show (0 : ℝ) ≤ 4 * μ by positivity)
  rwa [nsKappa_eq_collarKappa] at h

theorem hasDerivAt_annulusOpEntry {μ L : ℝ} (hμ : 0 < μ) (hL : 0 < L) (i j : Fin 2) (n : ℤ) :
    HasDerivAt (fun m => annulusOpEntry (1 / 2) m L i j n) (annulusEntryDeriv μ L i j n) μ := by
  set ν : ℝ := (n : ℝ) + 1 / 2
  have hκ := hasDerivAt_collarKappa ν hμ
  have hpos := collarKappa_pos ν hμ
  have hA := (hasDerivAt_annulusDtN_entry (κ := collarKappa ν μ) (L := L) (by positivity) i j).comp
    μ hκ
  have h := ((hA.const_mul (1 / 4)).add_const
    (ν / 4 * (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j)).div_const (traceWeight ν)
  convert h using 1
  simp only [annulusEntryDeriv, ν]; ring

theorem hasDerivAt_halfCylEntry {μ : ℝ} (hμ : 0 < μ) (i j : Fin 2) (n : ℤ) :
    HasDerivAt (fun m => halfCylEntry (1 / 2) m i j n) (halfCylEntryDeriv μ i j n) μ := by
  set ν : ℝ := (n : ℝ) + 1 / 2
  have hκ := hasDerivAt_collarKappa ν hμ
  have h := (((hκ.const_mul (1 / 4)).mul_const ((1 : Matrix (Fin 2) (Fin 2) ℝ) i j)).add_const
    (ν / 4 * (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) i j)).div_const (traceWeight ν)
  convert h using 1
  · funext m
    rw [CapDtN.halfCylEntry_apply]
  · simp only [halfCylEntryDeriv, ν]; ring

theorem abs_quarter_two_div {D κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) :
    |1 / 4 * D * (2 / κ) / w| = 1 / 2 * |D| * (1 / (κ * w)) := by
  rw [abs_div, abs_mul, abs_mul, abs_of_pos hw, abs_of_pos (by positivity : (0 : ℝ) < 2 / κ),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  field_simp
  ring

theorem quarter_two_div_sub {A B κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w) :
    1 / 4 * A * (2 / κ) / w - 1 / 4 * B * (2 / κ) / w = 1 / 2 * (A - B) / (κ * w) := by
  field_simp
  ring

theorem abs_one_matrix_le (i j : Fin 2) : |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤ 1 := by
  fin_cases i <;> fin_cases j <;> simp

/-- `|∂μ annulusOpEntry| ≤ (9/2)/ν²`, uniformly in `μ > 0`. -/
theorem abs_annulusEntryDeriv_le {μ L : ℝ} (hμ : 0 < μ) (hL : 2 ≤ L) (i j : Fin 2) (n : ℤ) :
    |annulusEntryDeriv μ L i j n| ≤ 9 / 2 * nsInvSq n := by
  set ν : ℝ := (n : ℝ) + 1 / 2
  set κ := collarKappa ν μ
  have hκ : 0 < κ := collarKappa_pos ν hμ
  have hκ2 : 1 / 2 ≤ κ := half_le_collarKappa n hμ.le
  have hx : 1 ≤ κ * L := by nlinarith
  have hD := abs_annulusDtNDeriv_le hκ hx i j
  have hw := traceWeight_pos ν
  have hinv := inv_kappa_weight_le n hμ.le
  have e : |annulusEntryDeriv μ L i j n| =
      1 / 2 * |annulusDtNDeriv κ L i j| * (1 / (κ * traceWeight ν)) :=
    abs_quarter_two_div hκ hw
  rw [e]
  have h0 : 0 ≤ 1 / (κ * traceWeight ν) := by positivity
  calc 1 / 2 * |annulusDtNDeriv κ L i j| * (1 / (κ * traceWeight ν))
      ≤ 1 / 2 * 9 * nsInvSq n := by
        refine mul_le_mul (by linarith) hinv h0 (by norm_num)
    _ = 9 / 2 * nsInvSq n := by ring

/-- `|∂μ halfCylEntry| ≤ (1/2)/ν²`. -/
theorem abs_halfCylEntryDeriv_le {μ : ℝ} (hμ : 0 < μ) (i j : Fin 2) (n : ℤ) :
    |halfCylEntryDeriv μ i j n| ≤ 1 / 2 * nsInvSq n := by
  set ν : ℝ := (n : ℝ) + 1 / 2
  set κ := collarKappa ν μ
  have hκ : 0 < κ := collarKappa_pos ν hμ
  have hw := traceWeight_pos ν
  have hinv := inv_kappa_weight_le n hμ.le
  have e : |halfCylEntryDeriv μ i j n| =
      1 / 2 * |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| * (1 / (κ * traceWeight ν)) :=
    abs_quarter_two_div hκ hw
  rw [e]
  have h0 : 0 ≤ 1 / (κ * traceWeight ν) := by positivity
  have h1 := abs_one_matrix_le i j
  calc 1 / 2 * |(1 : Matrix (Fin 2) (Fin 2) ℝ) i j| * (1 / (κ * traceWeight ν))
      ≤ 1 / 2 * 1 * nsInvSq n := by
        refine mul_le_mul (by linarith) hinv h0 (by norm_num)
    _ = 1 / 2 * nsInvSq n := by ring

/-- **The annulus against the half-cylinder, differentiated**:
`|∂μ annulusOpEntry − ∂μ halfCylEntry| ≤ 32 κ e^{−κ L/2}`. -/
theorem abs_annulusEntryDeriv_sub_halfCyl_le {μ L : ℝ} (hμ : 0 < μ) (hL : 2 ≤ L) (i j : Fin 2)
    (n : ℤ) :
    |annulusEntryDeriv μ L i j n - halfCylEntryDeriv μ i j n| ≤
      32 * nsModeTerm (L / 2) (4 * μ) n := by
  set ν : ℝ := (n : ℝ) + 1 / 2
  set κ := collarKappa ν μ
  have hκ : 0 < κ := collarKappa_pos ν hμ
  have hκ2 : 1 / 2 ≤ κ := half_le_collarKappa n hμ.le
  have hx : 1 ≤ κ * L := by nlinarith
  have hD := abs_annulusDtNDeriv_sub_le hκ hx i j
  have hw := traceWeight_pos ν
  have hw1 : 1 ≤ traceWeight ν := le_max_left _ _
  have hE := exp_neg_mul_one_add_two_mul_le (x := κ * L) (by linarith)
  have e : annulusEntryDeriv μ L i j n - halfCylEntryDeriv μ i j n =
      1 / 2 * (annulusDtNDeriv κ L i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) /
        (κ * traceWeight ν) :=
    quarter_two_div_sub hκ hw
  have hmode : nsModeTerm (L / 2) (4 * μ) n = κ * Real.exp (-(κ * L / 2)) := by
    rw [show -(κ * L / 2) = -κ * (L / 2) by ring]; rfl
  rw [e, hmode, abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < κ * traceWeight ν),
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), div_le_iff₀ (by positivity)]
  have hexp : Real.exp (-(κ * L / 2)) = Real.exp (-(κ * L / 2)) := rfl
  have hE2 : Real.exp (-(κ * L)) * (1 + 2 * (κ * L)) ≤ 4 * Real.exp (-(κ * L / 2)) := by
    simpa [div_eq_mul_inv] using hE
  have hep := Real.exp_pos (-(κ * L / 2))
  have h1 : 1 / 2 * |annulusDtNDeriv κ L i j - (1 : Matrix (Fin 2) (Fin 2) ℝ) i j| ≤
      8 * Real.exp (-(κ * L / 2)) := by nlinarith
  have h2 : 8 * Real.exp (-(κ * L / 2)) ≤ 32 * (κ * Real.exp (-(κ * L / 2))) * (κ * traceWeight ν) := by
    have hk : 1 / 4 ≤ κ * κ := by nlinarith
    have hkw : 1 / 4 ≤ κ * κ * traceWeight ν := by nlinarith
    nlinarith
  linarith

/-! ### The cap entries along a curve `μ ↦ (κ(μ), b(μ))` -/

/-- The derivative of `capReflection κ T b` along a curve with velocities `κ′`, `b′`. -/
def capReflDeriv (κ κ' b b' T : ℝ) : ℝ :=
  Real.exp (-2 * κ * T) * (-2 * T * κ') * (κ - b) / (κ + b) +
    Real.exp (-2 * κ * T) * (2 * b * κ' - 2 * κ * b') / (κ + b) ^ 2

/-- The derivative of `capDtN κ T b` along a curve with velocities `κ′`, `b′`. -/
def capDtNDeriv (κ κ' b b' T : ℝ) : ℝ :=
  κ' * (1 - capReflection κ T b) / (1 + capReflection κ T b) -
    2 * κ * capReflDeriv κ κ' b b' T / (1 + capReflection κ T b) ^ 2

theorem hasDerivAt_capReflection_curve {k β : ℝ → ℝ} {k' β' μ T : ℝ} (hk : HasDerivAt k k' μ)
    (hβ : HasDerivAt β β' μ) (hkb : k μ + β μ ≠ 0) :
    HasDerivAt (fun m => capReflection (k m) T (β m)) (capReflDeriv (k μ) k' (β μ) β' T) μ := by
  have hX := ((hk.const_mul (-2)).mul_const T).exp
  have h := (hX.mul (hk.sub hβ)).div (hk.add hβ) hkb
  unfold capReflection capReflDeriv
  convert h using 1
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
  field_simp
  ring

/-- **The `μ`-derivative of the cap DtN along the curve**. -/
theorem hasDerivAt_capDtN_curve {k β : ℝ → ℝ} {k' β' μ T : ℝ} (hk : HasDerivAt k k' μ)
    (hβ : HasDerivAt β β' μ) (hkpos : 0 < k μ) (hβ0 : 0 ≤ β μ) (hT : 0 ≤ T) :
    HasDerivAt (fun m => capDtN (k m) T (β m)) (capDtNDeriv (k μ) k' (β μ) β' T) μ := by
  have hr := hasDerivAt_capReflection_curve (T := T) hk hβ (by linarith)
  have h1r := (one_add_capReflection_pos hkpos hT hβ0).ne'
  have h := (hk.mul (hr.const_sub 1)).div (hr.const_add 1) h1r
  unfold capDtN capDtNDeriv
  convert h using 1
  simp only [Pi.mul_apply]
  field_simp
  ring

theorem mul_exp_neg_le_one {x : ℝ} : x * Real.exp (-x) ≤ 1 := by
  have h1 := Real.add_one_le_exp x
  have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h3 := Real.exp_pos (-x)
  nlinarith

set_option maxHeartbeats 1600000 in
/-- **The cap derivative against the half-cylinder** (`κ′ = 2/κ`, `b ≥ 0`, `|b′| ≤ D κ`,
`κ ≥ ½`, `T ≥ 1`): `|∂μ capDtN − 2/κ| ≤ (192 + 16 D) κ e^{−κT}`. -/
theorem abs_capDtNDeriv_sub_le {κ b b' T D : ℝ} (hκ : 1 / 2 ≤ κ) (hb : 0 ≤ b)
    (hb' : |b'| ≤ D * κ) (hT : 1 ≤ T) :
    |capDtNDeriv κ (2 / κ) b b' T - 2 / κ| ≤ (192 + 16 * D) * (κ * Real.exp (-(κ * T))) := by
  have hκ0 : 0 < κ := by linarith
  have hT0 : 0 ≤ T := by linarith
  have hD : 0 ≤ D := by
    have := (abs_nonneg b').trans hb'
    by_contra h; push_neg at h; nlinarith
  have hinv : 1 / κ ≤ 2 := by rw [div_le_iff₀ hκ0]; linarith
  set X := Real.exp (-2 * κ * T) with hXdef
  set Y := Real.exp (-(κ * T)) with hYdef
  have hX0 : 0 < X := Real.exp_pos _
  have hY0 : 0 < Y := Real.exp_pos _
  have hXY : X = Y * Y := by rw [hXdef, hYdef, ← Real.exp_add]; ring_nf
  have hY1 : Y ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hXhalf : X ≤ 1 / 2 := by
    have := exp_neg_le_half (x := 2 * κ * T) (by nlinarith)
    rw [hXdef]; simpa [neg_mul] using this
  have hκTY : κ * T * Y ≤ 1 := mul_exp_neg_le_one
  set r := capReflection κ T b with hrdef
  set r' := capReflDeriv κ (2 / κ) b b' T with hr'def
  have hr : |r| ≤ X := abs_capReflection_le hκ0 hb
  have hr' := abs_le.mp hr
  have h1r : 1 / 2 ≤ 1 + r := by linarith
  have hkb : 0 < κ + b := by linarith
  -- the reflection derivative
  have ht1 : |X * (-2 * T * (2 / κ)) * (κ - b) / (κ + b)| ≤ 8 * T * X := by
    rw [abs_div, abs_of_pos hkb, div_le_iff₀ hkb, abs_mul, abs_mul, abs_of_pos hX0, abs_mul,
      abs_mul, abs_of_nonpos (by norm_num : (-2 : ℝ) ≤ 0), abs_of_nonneg hT0,
      abs_of_pos (by positivity : (0 : ℝ) < 2 / κ)]
    have hkb' : |κ - b| ≤ κ + b := by rw [abs_le]; constructor <;> linarith
    have h2k : 2 / κ ≤ 4 := by rw [div_le_iff₀ hκ0]; linarith
    have e1 : 0 ≤ X * (-(-2) * T) := by positivity
    calc X * (-(-2) * T * (2 / κ)) * |κ - b| ≤ X * (-(-2) * T * 4) * (κ + b) := by
          have := mul_le_mul_of_nonneg_left h2k e1
          refine mul_le_mul ?_ hkb' (abs_nonneg _) (by positivity)
          nlinarith
      _ = 8 * T * X * (κ + b) := by ring
  have ht2 : |X * (2 * b * (2 / κ) - 2 * κ * b') / (κ + b) ^ 2| ≤ (4 + 2 * D) * X := by
    rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (κ + b) ^ 2), div_le_iff₀ (by positivity),
      abs_mul, abs_of_pos hX0]
    have hA : |2 * b * (2 / κ) - 2 * κ * b'| ≤ (4 + 2 * D) * (κ + b) ^ 2 := by
      refine (abs_sub _ _).trans ?_
      have h2k : 2 / κ ≤ 4 := by rw [div_le_iff₀ hκ0]; linarith
      have e1 : |2 * b * (2 / κ)| ≤ 8 * b := by
        rw [abs_of_nonneg (by positivity)]; nlinarith
      have e2 : |2 * κ * b'| ≤ 2 * D * κ ^ 2 := by
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * κ)]; nlinarith
      have e3 : 2 * b ≤ (κ + b) ^ 2 := by
        have : 0 ≤ (4 * κ - 2) * b := mul_nonneg (by linarith) hb
        nlinarith [sq_nonneg (κ - b)]
      have e4 : κ ^ 2 ≤ (κ + b) ^ 2 := by nlinarith
      nlinarith
    calc X * |2 * b * (2 / κ) - 2 * κ * b'| ≤ X * ((4 + 2 * D) * (κ + b) ^ 2) :=
          mul_le_mul_of_nonneg_left hA hX0.le
      _ = (4 + 2 * D) * X * (κ + b) ^ 2 := by ring
  have hr'b : |r'| ≤ X * (8 * T + 4 + 2 * D) := by
    have e : r' = X * (-2 * T * (2 / κ)) * (κ - b) / (κ + b) +
        X * (2 * b * (2 / κ) - 2 * κ * b') / (κ + b) ^ 2 := rfl
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
  -- the DtN derivative
  have e : capDtNDeriv κ (2 / κ) b b' T - 2 / κ =
      -(2 * (2 / κ) * r / (1 + r)) - 2 * κ * r' / (1 + r) ^ 2 := by
    have : capDtNDeriv κ (2 / κ) b b' T =
        2 / κ * (1 - r) / (1 + r) - 2 * κ * r' / (1 + r) ^ 2 := rfl
    rw [this]
    field_simp
    ring
  rw [e]
  clear_value r' r X Y
  have hA : |2 * (2 / κ) * r / (1 + r)| ≤ 16 * X := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 1 + r), div_le_iff₀ (by linarith : (0 : ℝ) < 1 + r), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * (2 / κ))]
    have h2k : 2 / κ ≤ 4 := by rw [div_le_iff₀ hκ0]; linarith
    have a1 : 2 * (2 / κ) * |r| ≤ 2 * 4 * X :=
      mul_le_mul (by linarith) hr (abs_nonneg _) (by norm_num)
    have a2 : 0 ≤ 8 * X * (2 * (1 + r) - 1) := mul_nonneg (by positivity) (by linarith)
    linarith
  have h1r0 : 0 < 1 + r := by linarith
  have h1r2 : 0 < (1 + r) ^ 2 := pow_pos h1r0 2
  have hB : |2 * κ * r' / (1 + r) ^ 2| ≤ 8 * κ * (X * (8 * T + 4 + 2 * D)) := by
    rw [abs_div, abs_of_pos h1r2, div_le_iff₀ h1r2, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * κ)]
    have h14 : 1 / 4 ≤ (1 + r) ^ 2 := by
      have := pow_le_pow_left₀ (by norm_num) h1r 2
      norm_num at this ⊢; linarith
    have hW : 0 ≤ X * (8 * T + 4 + 2 * D) := mul_nonneg hX0.le (by linarith)
    have h1 : 2 * κ * |r'| ≤ 2 * κ * (X * (8 * T + 4 + 2 * D)) :=
      mul_le_mul_of_nonneg_left hr'b (by positivity)
    have h2 : 2 * κ * (X * (8 * T + 4 + 2 * D)) ≤
        8 * κ * (X * (8 * T + 4 + 2 * D)) * (1 + r) ^ 2 := by
      have := mul_le_mul_of_nonneg_left h14 (by positivity : (0 : ℝ) ≤ 8 * κ * (X * (8 * T + 4 + 2 * D)))
      linarith
    linarith
  refine (abs_sub _ _).trans ?_
  rw [abs_neg]
  -- collect
  have hTX : κ * T * X ≤ Y := by
    calc κ * T * X = (κ * T * Y) * Y := by rw [hXY]; ring
      _ ≤ 1 * Y := mul_le_mul_of_nonneg_right hκTY hY0.le
      _ = Y := one_mul _
  have hXY' : X ≤ Y := by rw [hXY]; exact mul_le_of_le_one_left hY0.le hY1
  have hYk : Y ≤ 2 * (κ * Y) := by
    have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 * κ by linarith) hY0.le
    linarith
  have hkXY : κ * X ≤ κ * Y := mul_le_mul_of_nonneg_left hXY' hκ0.le
  have hfin : 16 * X + 8 * κ * (X * (8 * T + 4 + 2 * D)) ≤ (192 + 16 * D) * (κ * Y) := by
    have a4 : 16 * D * (κ * X) ≤ 16 * D * (κ * Y) :=
      mul_le_mul_of_nonneg_left hkXY (by linarith)
    have e2 : 8 * κ * (X * (8 * T + 4 + 2 * D)) =
        64 * (κ * T * X) + 32 * (κ * X) + 16 * D * (κ * X) := by ring
    have e3 : (192 + 16 * D) * (κ * Y) = 192 * (κ * Y) + 16 * D * (κ * Y) := by ring
    rw [e2, e3]
    linarith
  linarith

/-! ### The cap entries in `μ` -/

/-- `∂μ capDiskEntry (capCutDtN T μ (b μ)) n`, for Robin data with `∂μ b = b′`. -/
def capEntryDeriv (T μ : ℝ) (b b' : ℤ → ℝ) (n : ℤ) : ℝ :=
  1 / 4 * capDtNDeriv (collarKappa ((n : ℝ) + 1 / 2) μ) (2 / collarKappa ((n : ℝ) + 1 / 2) μ)
    (b n) (b' n) T / traceWeight ((n : ℝ) + 1 / 2)

theorem hasDerivAt_capDiskEntry {T μ : ℝ} (hμ : 0 < μ) (hT : 0 ≤ T) {b b' : ℝ → ℤ → ℝ} (n : ℤ)
    (hb : HasDerivAt (fun m => b m n) (b' μ n) μ) (hb0 : 0 ≤ b μ n) :
    HasDerivAt (fun m => CapDtN.capDiskEntry (CapDtN.capCutDtN T m (b m)) n)
      (capEntryDeriv T μ (b μ) (b' μ) n) μ := by
  set ν : ℝ := (n : ℝ) + 1 / 2
  have hκ := hasDerivAt_collarKappa ν hμ
  have hC := hasDerivAt_capDtN_curve (T := T) hκ hb (collarKappa_pos ν hμ) hb0 hT
  have h := ((hC.sub_const ν).const_mul (1 / 4)).div_const (traceWeight ν)
  convert h using 1

theorem abs_capEntryDeriv_sub_halfCyl_le {T μ D : ℝ} (hμ : 0 < μ) (hT : 1 ≤ T)
    {b b' : ℤ → ℝ} (n : ℤ) (hb0 : 0 ≤ b n)
    (hb' : |b' n| ≤ D * collarKappa ((n : ℝ) + 1 / 2) μ) :
    |capEntryDeriv T μ b b' n - 1 / 4 * (2 / collarKappa ((n : ℝ) + 1 / 2) μ) /
        traceWeight ((n : ℝ) + 1 / 2)| ≤ (48 + 4 * D) * nsModeTerm T (4 * μ) n := by
  set ν : ℝ := (n : ℝ) + 1 / 2
  set κ := collarKappa ν μ
  have hκ2 : 1 / 2 ≤ κ := half_le_collarKappa n hμ.le
  have hw := traceWeight_pos ν
  have hw1 : 1 ≤ traceWeight ν := le_max_left _ _
  have hC := abs_capDtNDeriv_sub_le hκ2 hb0 hb' hT
  have hmode : nsModeTerm T (4 * μ) n = κ * Real.exp (-(κ * T)) := by
    rw [show -(κ * T) = -κ * T by ring]; rfl
  have e : capEntryDeriv T μ b b' n - 1 / 4 * (2 / κ) / traceWeight ν =
      1 / 4 * (capDtNDeriv κ (2 / κ) (b n) (b' n) T - 2 / κ) / traceWeight ν := by
    simp only [capEntryDeriv]; ring
  rw [e, hmode, abs_div, abs_of_pos hw, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4),
    div_le_iff₀ hw]
  have hD : 0 ≤ D := by
    have := (abs_nonneg (b' n)).trans hb'
    by_contra h; push_neg at h; nlinarith
  have h0 : 0 ≤ κ * Real.exp (-(κ * T)) := by positivity
  have := mul_le_mul_of_nonneg_left hw1 (by positivity : (0 : ℝ) ≤ (48 + 4 * D) * (κ * Real.exp (-(κ * T))))
  linarith

/-- A `μ`-uniform summable majorant of `κ e^{−κT}`: `≤ |ν| e^{−|ν| T}` (`T ≥ 2`). -/
theorem nsModeTerm_le_zero {T μ : ℝ} (hμ : 0 ≤ μ) (hT : 2 ≤ T) (n : ℤ) :
    nsModeTerm T (4 * μ) n ≤ nsModeTerm T 0 n := by
  have hm := nsKappa_pos n (le_refl (0 : ℝ))
  have hm2 := half_le_nsKappa n (le_refl (0 : ℝ))
  have hmk : nsKappa n 0 ≤ nsKappa n (4 * μ) := Real.sqrt_le_sqrt (by linarith)
  exact mul_exp_neg_le_of_le hm (by nlinarith) hmk

theorem abs_capEntryDeriv_le {T μ D : ℝ} (hμ : 0 < μ) (hT : 2 ≤ T)
    {b b' : ℤ → ℝ} (n : ℤ) (hb0 : 0 ≤ b n)
    (hb' : |b' n| ≤ D * collarKappa ((n : ℝ) + 1 / 2) μ) :
    |capEntryDeriv T μ b b' n| ≤ 1 / 2 * nsInvSq n + (48 + 4 * D) * nsModeTerm T 0 n := by
  have h1 := abs_capEntryDeriv_sub_halfCyl_le hμ (by linarith : (1 : ℝ) ≤ T) n hb0 hb'
  have h2 := nsModeTerm_le_zero hμ.le hT n
  have hD : 0 ≤ D := by
    have := (abs_nonneg (b' n)).trans hb'
    have hk := collarKappa_pos ((n : ℝ) + 1 / 2) hμ
    by_contra h; push_neg at h; nlinarith
  have h3 := abs_halfCylEntryDeriv_le hμ 0 0 n
  have e3 : halfCylEntryDeriv μ 0 0 n = 1 / 4 * (2 / collarKappa ((n : ℝ) + 1 / 2) μ) /
      traceWeight ((n : ℝ) + 1 / 2) := by
    simp [halfCylEntryDeriv]
  rw [e3] at h3
  calc |capEntryDeriv T μ b b' n|
      ≤ |capEntryDeriv T μ b b' n - 1 / 4 * (2 / collarKappa ((n : ℝ) + 1 / 2) μ) /
          traceWeight ((n : ℝ) + 1 / 2)| + |1 / 4 * (2 / collarKappa ((n : ℝ) + 1 / 2) μ) /
          traceWeight ((n : ℝ) + 1 / 2)| := by
        have := abs_add_le (capEntryDeriv T μ b b' n - 1 / 4 * (2 / collarKappa ((n : ℝ) + 1 / 2) μ) /
          traceWeight ((n : ℝ) + 1 / 2)) (1 / 4 * (2 / collarKappa ((n : ℝ) + 1 / 2) μ) /
          traceWeight ((n : ℝ) + 1 / 2))
        simpa using this
    _ ≤ (48 + 4 * D) * nsModeTerm T (4 * μ) n + 1 / 2 * nsInvSq n := add_le_add h1 h3
    _ ≤ _ := by nlinarith

end ArithCoh.Jorgenson.Gluing.Convergence
