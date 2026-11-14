module

public import RequestProject.Jorgenson.Gluing.NSCylinderDtN
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# R3e: the constant-mode (ν = 0) block of the scalar DtN comparison: the hand computation

On the scalar Laplacian the twist is `ν = n` instead of `n + ½`. The mode `ν = 0` (constants on
each cut circle, the 2-dimensional space `C`) is not uniformly invertible as `λ → 0`. This is the
genuinely new piece of C2 (`docs/Jorgenson/C2_PLAN.md`, R3e). This file proves the explicit
ingredients of the 2×2 Schur-block computation, with no operator theory:

* **`annulusDtN_det`**: the flat-cylinder DtN block of one angular mode has `det = κ²`.
  For `ν = 0`, `κ = collarKappa 0 λ = 2√λ`, so `det = 4λ`: one simple zero at `λ = 0`, the
  constant mode;
* **`annulusDtN_diag_tendsto`**, **`annulusDtN_off_tendsto`**: as `κ → 0⁺` the block tends to
  `L⁻¹ [[1, −1], [−1, 1]]` (`zeroBlock`), the rank-one neck block of the plan;
* **`det_smul_zeroBlock_add`**: `det(a·[[1,−1],[−1,1]] + t·Q) = a t ⟨𝟙, Q 𝟙⟩ + t² det Q`.
  A Schur block `s(λ) = L⁻¹ zeroBlock + λ Q + o(λ)` therefore has `det s(λ)/λ → L⁻¹⟨𝟙, Q 𝟙⟩`;
* **`tendsto_log_sub_log_of_div`**, **`tendsto_altLog_of_div`**: if `det sᵢ(λ)/λ → cᵢ > 0`,
  then `log det sᵢ(λ) − log λ → log cᵢ`. In the alternating sum of the four surfaces the
  `log λ` (the four `1/λ` poles) cancel: `Σ± log det sᵢ(λ) → Σ± log cᵢ`;
* **`integral_Ioi_zero_of_hasDerivAt_of_tendsto`**: FTC on `(0, ∞)` with one-sided limits;
* **`neg_half_integral_altLogDet`**: the Schur-block part `χ = Σ± ∂_λ log det sᵢ` of the
  Krein integrand satisfies `−½ ∫₀^∞ χ = ½ (Σ± log cᵢ − ℓ_∞)`, where `ℓ_∞` is the large-`λ`
  limit of `Σ± log det sᵢ`. This is the form in which `ScalarAssembly.ScalarPairResiduals.hzero`
  is to be discharged.
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory

namespace ArithCoh.Jorgenson.JoLu.ScalarSchur

open ArithCoh.Jorgenson.Gluing

/-! ### The flat-cylinder block -/

theorem one_sub_exp_ne_zero {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) :
    1 - Real.exp (-2 * κ * L) ≠ 0 := by
  have : Real.exp (-2 * κ * L) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  linarith

/-- **`det` of the flat-cylinder DtN block is `κ²`** (`coth² − csch² = 1`). -/
theorem annulusDtN_det {κ L : ℝ} (hκ : 0 < κ) (hL : 0 < L) : (annulusDtN κ L).det = κ ^ 2 := by
  have hne := one_sub_exp_ne_zero hκ hL
  have hE : Real.exp (-2 * κ * L) = Real.exp (-κ * L) ^ 2 := exp_neg_two_mul κ L
  rw [Matrix.det_fin_two, annulusDtN]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  rw [hE] at hne ⊢
  generalize Real.exp (-κ * L) = E at hne ⊢
  rw [div_mul_div_comm, div_mul_div_comm, ← sub_div, div_eq_iff (mul_ne_zero hne hne)]
  ring

/-- The rank-one neck block `[[1, −1], [−1, 1]]` (kernel: the global constant `(1, 1)`). -/
def zeroBlock : Matrix (Fin 2) (Fin 2) ℝ := !![1, -1; -1, 1]

/-- **`det(a·zeroBlock + t·Q) = a t ⟨𝟙, Q 𝟙⟩ + t² det Q`.** -/
theorem det_smul_zeroBlock_add (a t : ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (a • zeroBlock + t • Q).det = a * t * (Q 0 0 + Q 0 1 + Q 1 0 + Q 1 1) + t ^ 2 * Q.det := by
  simp only [Matrix.det_fin_two, zeroBlock, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one]
  ring

/-- `(1 − e^{−2κL})/κ → 2L` as `κ → 0`, `κ ≠ 0`. -/
theorem tendsto_one_sub_exp_div (L : ℝ) :
    Tendsto (fun κ : ℝ => (1 - Real.exp (-2 * κ * L)) / κ) (𝓝[≠] 0) (𝓝 (2 * L)) := by
  have hd : HasDerivAt (fun κ : ℝ => 1 - Real.exp (-2 * κ * L)) (2 * L) 0 := by
    have h1 : HasDerivAt (fun κ : ℝ => -2 * κ * L) (-2 * L) 0 := by
      have := ((hasDerivAt_id (0 : ℝ)).const_mul (-2)).mul_const L
      simpa using this
    have h2 := (h1.exp).const_sub 1
    simpa using h2
  have hs := hd.tendsto_slope_zero
  refine hs.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ hκ
  simp only [zero_add, mul_zero, zero_mul, Real.exp_zero, sub_self, sub_zero, smul_eq_mul]
  rw [div_eq_inv_mul]

theorem tendsto_one_sub_exp_div' (L : ℝ) :
    Tendsto (fun κ : ℝ => (1 - Real.exp (-2 * κ * L)) / κ) (𝓝[>] 0) (𝓝 (2 * L)) :=
  (tendsto_one_sub_exp_div L).mono_left (nhdsWithin_mono _ fun _ h => ne_of_gt h)

/-- **Diagonal entry of the cylinder block as `κ → 0⁺`**: `κ coth κL → 1/L`. -/
theorem annulusDtN_diag_tendsto {L : ℝ} (hL : 0 < L) :
    Tendsto (fun κ => κ * (1 + Real.exp (-2 * κ * L)) / (1 - Real.exp (-2 * κ * L)))
      (𝓝[>] 0) (𝓝 (1 / L)) := by
  have hnum : Tendsto (fun κ : ℝ => 1 + Real.exp (-2 * κ * L)) (𝓝[>] 0) (𝓝 2) := by
    have : Continuous fun κ : ℝ => 1 + Real.exp (-2 * κ * L) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    convert h using 2; simp; norm_num
  have h := hnum.div (tendsto_one_sub_exp_div' L) (by positivity)
  have e : (2 : ℝ) / (2 * L) = 1 / L := by field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div]
  ring

/-- **Off-diagonal entry of the cylinder block as `κ → 0⁺`**: `−κ csch κL → −1/L`. -/
theorem annulusDtN_off_tendsto {L : ℝ} (hL : 0 < L) :
    Tendsto (fun κ => -(2 * κ * Real.exp (-κ * L)) / (1 - Real.exp (-2 * κ * L)))
      (𝓝[>] 0) (𝓝 (-(1 / L))) := by
  have hnum : Tendsto (fun κ : ℝ => -(2 * Real.exp (-κ * L))) (𝓝[>] 0) (𝓝 (-2)) := by
    have : Continuous fun κ : ℝ => -(2 * Real.exp (-κ * L)) := by fun_prop
    have h := (this.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    convert h using 2; simp
  have h := hnum.div (tendsto_one_sub_exp_div' L) (by positivity)
  have e : (-2 : ℝ) / (2 * L) = -(1 / L) := by field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : 0 < κ)
  simp only [Pi.div_apply]
  rw [div_div_eq_mul_div]
  ring

/-! ### Cancellation of the `log λ` poles -/

/-- If `d(λ)/λ → c > 0` as `λ → 0⁺`, then `log d(λ) − log λ → log c`. -/
theorem tendsto_log_sub_log_of_div {d : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (h : Tendsto (fun x => d x / x) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun x => Real.log (d x) - Real.log x) (𝓝[>] 0) (𝓝 (Real.log c)) := by
  have hl := ((Real.continuousAt_log hc.ne').tendsto).comp h
  refine hl.congr' ?_
  have hpos : ∀ᶠ x in 𝓝[>] (0 : ℝ), 0 < d x / x := h.eventually (eventually_gt_nhds hc)
  filter_upwards [hpos, self_mem_nhdsWithin] with x hq (hx : 0 < x)
  have hd : 0 < d x := by
    have := mul_pos hq hx
    rwa [div_mul_cancel₀ _ hx.ne'] at this
  simp only [Function.comp]
  rw [Real.log_div hd.ne' hx.ne']

/-- **The four `log λ` poles cancel.** If `dᵢ(λ)/λ → cᵢ > 0` on the four surfaces, then
`Σ± log dᵢ(λ) → Σ± log cᵢ` as `λ → 0⁺`. -/
theorem tendsto_altLog_of_div {d₁ d₀ d₁' d₀' : ℝ → ℝ} {c₁ c₀ c₁' c₀' : ℝ}
    (hc₁ : 0 < c₁) (hc₀ : 0 < c₀) (hc₁' : 0 < c₁') (hc₀' : 0 < c₀')
    (h₁ : Tendsto (fun x => d₁ x / x) (𝓝[>] 0) (𝓝 c₁))
    (h₀ : Tendsto (fun x => d₀ x / x) (𝓝[>] 0) (𝓝 c₀))
    (h₁' : Tendsto (fun x => d₁' x / x) (𝓝[>] 0) (𝓝 c₁'))
    (h₀' : Tendsto (fun x => d₀' x / x) (𝓝[>] 0) (𝓝 c₀')) :
    Tendsto (fun x => Real.log (d₁ x) - Real.log (d₀ x) - Real.log (d₁' x) + Real.log (d₀' x))
      (𝓝[>] 0) (𝓝 (Real.log c₁ - Real.log c₀ - Real.log c₁' + Real.log c₀')) := by
  have h := (((tendsto_log_sub_log_of_div hc₁ h₁).sub (tendsto_log_sub_log_of_div hc₀ h₀)).sub
    (tendsto_log_sub_log_of_div hc₁' h₁')).add (tendsto_log_sub_log_of_div hc₀' h₀')
  refine h.congr fun x => ?_
  ring

/-! ### The `λ`-integral of the Schur block -/

/-- **FTC on `(0, ∞)` with one-sided limits at both ends.** -/
theorem integral_Ioi_zero_of_hasDerivAt_of_tendsto {σ χ : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt σ (χ x) x) (hi : IntegrableOn χ (Ioi 0))
    (h0 : Tendsto σ (𝓝[>] 0) (𝓝 a)) (hinf : Tendsto σ atTop (𝓝 b)) :
    ∫ x in Ioi 0, χ x = b - a := by
  set f := Function.update σ 0 a with hfdef
  have hf0 : f 0 = a := Function.update_self _ _ _
  have hfx : ∀ x, x ≠ 0 → f x = σ x := fun x hx => Function.update_of_ne hx _ _
  have hcont : ContinuousWithinAt f (Ici 0) 0 := by
    rw [← continuousWithinAt_Ioi_iff_Ici]
    show Tendsto f (𝓝[>] 0) (𝓝 (f 0))
    rw [hf0]
    refine h0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact (hfx x hx.ne').symm
  have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt f (χ x) x := by
    intro x (hx : 0 < x)
    refine (hd x hx).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hx] with y hy
    exact hfx y hy.ne'
  have hinf' : Tendsto f atTop (𝓝 b) := by
    refine hinf.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    exact (hfx x hx.ne').symm
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hi hinf', hf0]

/-- **The Schur-block part of the Krein integrand, integrated by hand.** Let
`σ = Σ± log det sᵢ` (the four 2×2 constant-mode Schur complements) with `σ′ = χ` on `(0, ∞)`,
`χ` integrable, `det sᵢ(λ)/λ → cᵢ > 0` as `λ → 0⁺` and `σ → ℓ_∞` as `λ → ∞`. Then
`−½ ∫₀^∞ χ = ½ (Σ± log cᵢ − ℓ_∞)`. -/
theorem neg_half_integral_altLogDet {d₁ d₀ d₁' d₀' χ : ℝ → ℝ} {c₁ c₀ c₁' c₀' ℓ : ℝ}
    (hc₁ : 0 < c₁) (hc₀ : 0 < c₀) (hc₁' : 0 < c₁') (hc₀' : 0 < c₀')
    (hd : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt
      (fun y => Real.log (d₁ y) - Real.log (d₀ y) - Real.log (d₁' y) + Real.log (d₀' y))
      (χ x) x)
    (hi : IntegrableOn χ (Ioi 0))
    (h₁ : Tendsto (fun x => d₁ x / x) (𝓝[>] 0) (𝓝 c₁))
    (h₀ : Tendsto (fun x => d₀ x / x) (𝓝[>] 0) (𝓝 c₀))
    (h₁' : Tendsto (fun x => d₁' x / x) (𝓝[>] 0) (𝓝 c₁'))
    (h₀' : Tendsto (fun x => d₀' x / x) (𝓝[>] 0) (𝓝 c₀'))
    (hinf : Tendsto
      (fun y => Real.log (d₁ y) - Real.log (d₀ y) - Real.log (d₁' y) + Real.log (d₀' y))
      atTop (𝓝 ℓ)) :
    -(1 / 2) * ∫ x in Ioi 0, χ x =
      (1 / 2) * (Real.log c₁ - Real.log c₀ - Real.log c₁' + Real.log c₀' - ℓ) := by
  rw [integral_Ioi_zero_of_hasDerivAt_of_tendsto hd hi
    (tendsto_altLog_of_div hc₁ hc₀ hc₁' hc₀' h₁ h₀ h₁' h₀') hinf]
  ring

end ArithCoh.Jorgenson.JoLu.ScalarSchur
