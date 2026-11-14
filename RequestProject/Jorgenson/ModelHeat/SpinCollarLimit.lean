module

public import RequestProject.Jorgenson.ModelHeat.SpinHalfPlaneKernel
public import RequestProject.Jorgenson.ModelHeat.SpinFermiDistance

/-!
# Spin (NS) periodizations of an h-kernel: Jorgenson (4.13) and (4.14) for `S`

The input is a weight-one kernel `K = spinKernel F` (interface `SpinProfile`,
`SpinHalfPlaneKernel.lean`). Its spin structure is twisted (Neveu–Schwarz) around the core
geodesic, which is the paper's `S`: see the spike notes.

* `spinHypKernel F ℓ t z w = Σ_n (-1)^n K(t, z, e^{nℓ} w)` is the periodization over `Γ_ℓ` with the
  NS character. It equals Codex's `Cylinder.spinPeriodization ℓ (spinKernel F t)` (bridge file).
  Dilations have trivial automorphy factor.
* `spinConjKernel F ℓ t z w = Σ_n (-1)^n K(t, z, γ_ℓ^n w) · spinFactor γ_ℓ^n w` is the same object in
  the collar-to-cusp coordinates `Q_ℓ` of `CollarLimit.lean`. `spinParKernel` is the parabolic NS
  periodization `Σ_n (-1)^n K(t, z, w + n)` on `Γ₀ \ ℍ`.
  - `spinConjKernel_zero`: `spinConjKernel F 0 = spinParKernel F`.
  - `spinConjKernel_conjQ` (gauge identity):
    `spinConjKernel F ℓ t (Q_ℓ z) (Q_ℓ w) = σ(Q_ℓ,z) · spinHypKernel F ℓ t z w · conj σ(Q_ℓ,w)`.
    This uses the matrix identity `γ_ℓ^n Q_ℓ = Q_ℓ diag(e^{nℓ/2}, e^{-nℓ/2})` on the bottom row
    (`jac_conjGen_mul_conjQ`) and the cocycle.
* **(4.13) for S**, `tendstoUniformlyOn_spinConjKernel`: as `ℓ → 0` in `[0, ∞)`,
  `spinConjKernel F ℓ → spinParKernel F` uniformly on `[t₀,t₁] × K_{R,η} × K_{R,η}`. The proof is
  the scalar argument: an `ℓ`-uniform majorant `e^{|c|t₁}·e^{t₁}/(4πt₀)·w_R(n)` from
  `ConjugateFamily.conjTerm_le`, then Heine–Cantor. `tendstoUniformlyOn_spinHypKernel_gauge` is
  the same statement for `spinHypKernel` read through `Q_ℓ` with its gauge factors.
* **p. 26, unnumbered** (`norm_spinConjKernel_sub_le`, `norm_spinConjKernel_sub_spinPar_le`): for
  `|z - w| ≤ 1/4` and uniformly in `ℓ ∈ [0, 1/(4R)]`, `‖K_ℓ^S - K_h^S‖` and `‖K_ℓ^S - K_0^S‖` are
  `O(t^{-1} e^{ct} e^{-δ_R²/(8t)})`.
* **(4.14) for S**, `norm_spinHypKernel_point_le_gaussian`: if `κ ≤ ℓ cosh r` then
  `‖K^S_{A_ℓ}(t, x, y)‖ ≤ e^{ct} C(t,ε,κ) e^{-(1-2ε) d_{A_ℓ}(x,y)²/(4t)}`, uniformly in `ℓ > 0` and
  in `y`. The Gaussian constant is `4/(1-2ε)` for any `ε > 0`, not the printed `4`. Domination
  discards the NS cancellation.
-/

@[expose] public noncomputable section

open Real Set Filter Topology UpperHalfPlane ComplexConjugate

namespace ArithCoh.Jorgenson.ModelHeat

open Degeneration.Cylinder (point warp)

/-! ### Dilation invariance -/

theorem spinPhase_dil (ℓ : ℝ) (m : ℤ) (z w : ℍ) :
    spinPhase (dil ℓ m z) (dil ℓ m w) = spinPhase z w := by
  unfold spinPhase
  rw [coe_dil, coe_dil, map_mul, Complex.conj_ofReal]
  set E : ℝ := Real.exp (m * ℓ)
  have hE : 0 < E := Real.exp_pos _
  have h1 : (E : ℂ) * (z : ℂ) - conj ((E : ℂ) * (w : ℂ)) = (E : ℂ) * ((z : ℂ) - conj (w : ℂ)) := by
    rw [map_mul, Complex.conj_ofReal]; ring
  rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg hE.le]
  have hN := sub_conj_ne_zero z w
  have hn : (‖(z : ℂ) - conj (w : ℂ)‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hN).ne'
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  push_cast
  field_simp

theorem spinKernel_dil (F : SpinProfile) (t ℓ : ℝ) (m : ℤ) (z w : ℍ) :
    spinKernel F t (dil ℓ m z) (dil ℓ m w) = spinKernel F t z w := by
  rw [spinKernel, spinKernel, spinPhase_dil, (isometry_dil ℓ m).dist_eq]

/-! ### The NS periodization over `Γ_ℓ` -/

/-- One term `(-1)^n K(t, z, e^{nℓ} w)`. -/
def spinHypTerm (F : SpinProfile) (ℓ t : ℝ) (z w : ℍ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * spinKernel F t z (dil ℓ n w)

/-- The NS (alternating) periodization over `Γ_ℓ`. -/
def spinHypKernel (F : SpinProfile) (ℓ t : ℝ) (z w : ℍ) : ℂ := ∑' n : ℤ, spinHypTerm F ℓ t z w n

theorem norm_neg_one_zpow (n : ℤ) : ‖(-1 : ℂ) ^ n‖ = 1 := by
  rw [norm_zpow, norm_neg, norm_one, one_zpow]

theorem norm_spinHypTerm_le (F : SpinProfile) {ℓ t : ℝ} (ht : 0 < t) (z w : ℍ) (n : ℤ) :
    ‖spinHypTerm F ℓ t z w n‖ ≤ Real.exp (F.c * t) * hypTerm ℓ t z w n := by
  rw [spinHypTerm, norm_mul, norm_neg_one_zpow, one_mul]
  exact norm_spinKernel_le F ht z _

theorem summable_spinHypTerm (F : SpinProfile) {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (z w : ℍ) :
    Summable (spinHypTerm F ℓ t z w) :=
  Summable.of_norm_bounded ((summable_hypTerm hℓ ht z w).mul_left _)
    (norm_spinHypTerm_le F ht z w)

/-- **Domination by the scalar periodization**: `‖K^S_ℓ‖ ≤ e^{ct} K_ℓ`. -/
theorem norm_spinHypKernel_le (F : SpinProfile) {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : 0 < t) (z w : ℍ) :
    ‖spinHypKernel F ℓ t z w‖ ≤ Real.exp (F.c * t) * hypKernel ℓ t z w := by
  unfold spinHypKernel hypKernel
  rw [← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm ?_).trans ?_
  · exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (norm_spinHypTerm_le F ht z w)
      ((summable_hypTerm hℓ ht z w).mul_left _)
  · exact Summable.tsum_le_tsum (norm_spinHypTerm_le F ht z w)
      (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (norm_spinHypTerm_le F ht z w)
        ((summable_hypTerm hℓ ht z w).mul_left _))
      ((summable_hypTerm hℓ ht z w).mul_left _)

/-- NS monodromy in the second variable: `K^S_ℓ(t, z, e^ℓ w) = -K^S_ℓ(t, z, w)`. -/
theorem spinHypKernel_dil_right (F : SpinProfile) (ℓ t : ℝ) (z w : ℍ) :
    spinHypKernel F ℓ t z (dil ℓ 1 w) = -spinHypKernel F ℓ t z w := by
  unfold spinHypKernel spinHypTerm
  simp only [dil_dil]
  rw [← tsum_neg]
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun n : ℤ => -((-1 : ℂ) ^ n * spinKernel F t z (dil ℓ n w)))]
  congr 1; funext n
  simp only [Equiv.coe_addRight, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
  ring

/-- Diagonal `Γ_ℓ`-invariance. -/
theorem spinHypKernel_dil_dil (F : SpinProfile) (ℓ t : ℝ) (z w : ℍ) (m : ℤ) :
    spinHypKernel F ℓ t (dil ℓ m z) (dil ℓ m w) = spinHypKernel F ℓ t z w := by
  unfold spinHypKernel spinHypTerm
  congr 1; funext n
  rw [dil_dil, add_comm, ← dil_dil, spinKernel_dil]

/-- NS monodromy in the first variable. -/
theorem spinHypKernel_dil_left (F : SpinProfile) (ℓ t : ℝ) (z w : ℍ) :
    spinHypKernel F ℓ t (dil ℓ 1 z) w = -spinHypKernel F ℓ t z w := by
  have h := spinHypKernel_dil_right F ℓ t (dil ℓ 1 z) w
  rw [spinHypKernel_dil_dil] at h
  rw [h, neg_neg]

/-! ### (4.14) for `S` -/

/-- **(4.14) for `S`, uniform in `ℓ`.** For `κ ≤ ℓ cosh r` and `0 < ε ≤ 1`,
`‖K^S_{A_ℓ}(t, x, y)‖ ≤ e^{ct} C(t, ε, κ) e^{-(1-2ε) d_{A_ℓ}(x,y)²/(4t)}`. -/
theorem norm_spinHypKernel_point_le_gaussian (F : SpinProfile) {ℓ t ε κ : ℝ} (hℓ : 0 < ℓ)
    (ht : 0 < t) (hε : 0 < ε) (hε1 : ε ≤ 1) (hκ : 0 < κ) {r : ℝ} (hr : κ ≤ warp ℓ r)
    (θ s φ : ℝ) :
    ‖spinHypKernel F ℓ t (point ℓ r θ) (point ℓ s φ)‖ ≤
      Real.exp (F.c * t) * offGaussConst t ε κ *
        Real.exp (-(1 - 2 * ε) * cylDist ℓ r θ s φ ^ 2 / (4 * t)) := by
  refine (norm_spinHypKernel_le F hℓ ht _ _).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hypKernel_point_le_gaussian hℓ ht hε hε1 hκ hr θ s φ) (Real.exp_pos _).le

/-! ### The conjugated (collar-to-cusp) and parabolic NS periodizations -/

theorem jac_conjGen (ℓ : ℝ) (n : ℤ) (w : ℍ) :
    jac (conjGen ℓ n) w = (gc ℓ n : ℂ) * w + (ga ℓ n : ℂ) := by
  simp [jac, conjGen]

theorem spinFactor_conjGen_zero_left (n : ℤ) (w : ℍ) : spinFactor (conjGen 0 n) w = 1 := by
  rw [spinFactor, jac_conjGen]
  simp [ga, gc]

theorem spinFactor_conjGen_zero_right (ℓ : ℝ) (w : ℍ) : spinFactor (conjGen ℓ 0) w = 1 := by
  rw [spinFactor, jac_conjGen]
  simp [ga, gc]

/-- One term `(-1)^n K(t, z, γ_ℓ^n w) σ(γ_ℓ^n, w)`. -/
def spinConjTerm (F : SpinProfile) (ℓ t : ℝ) (z w : ℍ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * spinKernel F t z (conjGen ℓ n • w) * spinFactor (conjGen ℓ n) w

/-- The NS periodization in the conjugated coordinates. -/
def spinConjKernel (F : SpinProfile) (ℓ t : ℝ) (z w : ℍ) : ℂ := ∑' n : ℤ, spinConjTerm F ℓ t z w n

/-- The parabolic NS periodization `K^S_0(t, z, w) = Σ_n (-1)^n K(t, z, w + n)` on `Γ₀ \ ℍ`. -/
def spinParKernel (F : SpinProfile) (t : ℝ) (z w : ℍ) : ℂ :=
  ∑' n : ℤ, (-1 : ℂ) ^ n * spinKernel F t z ((n : ℝ) +ᵥ w)

theorem spinConjKernel_zero (F : SpinProfile) (t : ℝ) (z w : ℍ) :
    spinConjKernel F 0 t z w = spinParKernel F t z w := by
  unfold spinConjKernel spinParKernel spinConjTerm
  congr 1; funext n
  rw [conjGen_zero_left_smul, spinFactor_conjGen_zero_left, mul_one]

theorem spinConjTerm_zero (F : SpinProfile) (ℓ t : ℝ) (z w : ℍ) :
    spinConjTerm F ℓ t z w 0 = spinKernel F t z w := by
  rw [spinConjTerm, conjGen_zero_right_smul, spinFactor_conjGen_zero_right]; simp

theorem norm_spinConjTerm_le (F : SpinProfile) {ℓ t : ℝ} (ht : 0 < t) (z w : ℍ) (n : ℤ) :
    ‖spinConjTerm F ℓ t z w n‖ ≤ Real.exp (F.c * t) * conjTerm ℓ t z w n := by
  rw [spinConjTerm, norm_mul, norm_mul, norm_neg_one_zpow, one_mul, norm_spinFactor, mul_one]
  exact norm_spinKernel_le F ht z _

theorem summable_spinConjTerm (F : SpinProfile) {ℓ R t : ℝ} (hℓ : 0 ≤ ℓ) (hℓR : ℓ * R ≤ 1 / 4)
    (ht : 0 < t) {z w : ℍ} (hz : ‖(z : ℂ)‖ ≤ R) (hw : ‖(w : ℂ)‖ ≤ R) :
    Summable (spinConjTerm F ℓ t z w) :=
  Summable.of_norm_bounded ((summable_conjTerm hℓ hℓR ht hz hw).mul_left _)
    (norm_spinConjTerm_le F ht z w)

/-! ### The gauge identity relating the two pictures -/

theorem conjQ_apply {ℓ : ℝ} (hℓ : 0 < ℓ) :
    conjQ ℓ 1 0 = Real.sqrt ℓ / 2 ∧ conjQ ℓ 1 1 = Real.sqrt ℓ / 2 ∧
      conjQ ℓ 0 0 = 1 / Real.sqrt ℓ ∧ conjQ ℓ 0 1 = -1 / Real.sqrt ℓ := by
  simp [conjQ, hℓ]

theorem jac_conjQ {ℓ : ℝ} (hℓ : 0 < ℓ) (w : ℍ) :
    jac (conjQ ℓ) w = ((Real.sqrt ℓ / 2 : ℝ) : ℂ) * w + ((Real.sqrt ℓ / 2 : ℝ) : ℂ) := by
  obtain ⟨h10, h11, -, -⟩ := conjQ_apply hℓ
  rw [jac, h10, h11]

/-- Bottom row of `γ_ℓ^n Q_ℓ = Q_ℓ diag(e^{nℓ/2}, e^{-nℓ/2})`. -/
theorem jac_conjGen_mul_conjQ {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℤ) (w : ℍ) :
    jac (conjGen ℓ n * conjQ ℓ) w =
      ((Real.exp (n * ℓ / 2))⁻¹ : ℝ) * jac (conjQ ℓ) (dil ℓ n w) := by
  obtain ⟨h10, h11, h00, h01⟩ := conjQ_apply hℓ
  have hs : 0 < Real.sqrt ℓ := Real.sqrt_pos.mpr hℓ
  have hs2 : Real.sqrt ℓ ^ 2 = ℓ := Real.sq_sqrt hℓ.le
  set E := Real.exp (n * ℓ / 2)
  have hE : 0 < E := Real.exp_pos _
  have hE2 : Real.exp (n * ℓ) = E ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hcosh : ga ℓ n = (E + E⁻¹) / 2 := by unfold ga; rw [Real.cosh_eq, Real.exp_neg]
  have hgc : gc ℓ n = ℓ / 2 * ((E - E⁻¹) / 2) := by unfold gc; rw [Real.sinh_eq, Real.exp_neg]
  have e10 : (conjGen ℓ n * conjQ ℓ) 1 0 = Real.sqrt ℓ * E / 2 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h00, h10]
    simp only [conjGen]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hcosh, hgc]
    field_simp
    nlinarith [hs2]
  have e11 : (conjGen ℓ n * conjQ ℓ) 1 1 = Real.sqrt ℓ * E⁻¹ / 2 := by
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h01, h11]
    simp only [conjGen]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    rw [hcosh, hgc]
    field_simp
    nlinarith [hs2]
  rw [jac, e10, e11, jac_conjQ hℓ, coe_dil, hE2]
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  push_cast
  field_simp

/-- Phase form: `σ(γ_ℓ^n, Q_ℓ w) σ(Q_ℓ, w) = σ(Q_ℓ, e^{nℓ} w)`. -/
theorem spinFactor_conjGen_conjQ {ℓ : ℝ} (hℓ : 0 < ℓ) (n : ℤ) (w : ℍ) :
    spinFactor (conjGen ℓ n) (conjQ ℓ • w) * spinFactor (conjQ ℓ) w =
      spinFactor (conjQ ℓ) (dil ℓ n w) := by
  exact phase_mul_of_pos (jac_ne_zero _ _) (jac_ne_zero _ _)
    (inv_pos.mpr (Real.exp_pos (n * ℓ / 2)))
    (by rw [← jac_mul, jac_conjGen_mul_conjQ hℓ])

theorem spinConjTerm_conjQ (F : SpinProfile) {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) (z w : ℍ) (n : ℤ) :
    spinConjTerm F ℓ t (conjQ ℓ • z) (conjQ ℓ • w) n =
      spinFactor (conjQ ℓ) z * spinHypTerm F ℓ t z w n * conj (spinFactor (conjQ ℓ) w) := by
  have h1 := spinFactor_conjGen_conjQ hℓ n w
  have h2 : spinFactor (conjGen ℓ n) (conjQ ℓ • w) =
      spinFactor (conjQ ℓ) (dil ℓ n w) * conj (spinFactor (conjQ ℓ) w) := by
    rw [← h1, mul_assoc, spinFactor_mul_conj, mul_one]
  rw [spinConjTerm, conjGen_smul_conj hℓ, spinKernel_smul, h2, spinHypTerm]
  have h3 := conj_spinFactor_mul (conjQ ℓ) (dil ℓ n w)
  linear_combination ((-1 : ℂ) ^ n * spinFactor (conjQ ℓ) z * spinKernel F t z (dil ℓ n w) *
    conj (spinFactor (conjQ ℓ) w)) * h3

/-- **Gauge identity**: the conjugated kernel is the `Γ_ℓ` NS periodization read through `Q_ℓ`. -/
theorem spinConjKernel_conjQ (F : SpinProfile) {ℓ : ℝ} (hℓ : 0 < ℓ) (t : ℝ) (z w : ℍ) :
    spinConjKernel F ℓ t (conjQ ℓ • z) (conjQ ℓ • w) =
      spinFactor (conjQ ℓ) z * spinHypKernel F ℓ t z w * conj (spinFactor (conjQ ℓ) w) := by
  unfold spinConjKernel spinHypKernel
  simp only [spinConjTerm_conjQ F hℓ]
  rw [tsum_mul_right, tsum_mul_left]

/-! ### Joint continuity and (4.13) -/

theorem continuous_spinFactor_conjGen {α : Type*} [TopologicalSpace α] (n : ℤ) {f : α → ℝ}
    {g : α → ℍ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun a => spinFactor (conjGen (f a) n) (g a)) := by
  have hj : Continuous (fun a => jac (conjGen (f a) n) (g a)) := by
    simp only [jac_conjGen]
    exact ((Complex.continuous_ofReal.comp ((continuous_gc n).comp hf)).mul
      (UpperHalfPlane.continuous_coe.comp hg)).add
      (Complex.continuous_ofReal.comp ((continuous_ga n).comp hf))
  unfold spinFactor
  exact hj.div (Complex.continuous_ofReal.comp hj.norm) fun x => by
    exact_mod_cast (norm_jac_pos _ _).ne'

theorem continuousAt_spinConjTerm (F : SpinProfile) (n : ℤ) {x : ℝ × ℝ × ℍ × ℍ}
    (hx : 0 < x.2.1) :
    ContinuousAt (fun y : ℝ × ℝ × ℍ × ℍ => spinConjTerm F y.1 y.2.1 y.2.2.1 y.2.2.2 n) x := by
  have hW : Continuous (fun y : ℝ × ℝ × ℍ × ℍ => conjGen y.1 n • y.2.2.2) :=
    continuous_conjGen_smul n continuous_fst continuous_snd.snd.snd
  have hK : ContinuousAt
      (fun y : ℝ × ℝ × ℍ × ℍ => spinKernel F y.2.1 y.2.2.1 (conjGen y.1 n • y.2.2.2)) x :=
    continuousAt_spinKernel F continuous_snd.fst continuous_snd.snd.fst hW hx
  have hS : Continuous (fun y : ℝ × ℝ × ℍ × ℍ => spinFactor (conjGen y.1 n) y.2.2.2) :=
    continuous_spinFactor_conjGen n continuous_fst continuous_snd.snd.snd
  have h1 : ContinuousAt (fun y : ℝ × ℝ × ℍ × ℍ =>
      (-1 : ℂ) ^ n * spinKernel F y.2.1 y.2.2.1 (conjGen y.1 n • y.2.2.2)) x :=
    ContinuousAt.mul (continuousAt_const (y := (-1 : ℂ) ^ n)) hK
  exact h1.mul hS.continuousAt

theorem exp_mul_le_of_mem {c t t₀ t₁ : ℝ} (ht₀ : 0 < t₀) (ht : t ∈ Icc t₀ t₁) :
    Real.exp (c * t) ≤ Real.exp (|c| * t₁) := by
  rw [Real.exp_le_exp]
  have h0 : 0 ≤ t := ht₀.le.trans ht.1
  calc c * t ≤ |c| * t := mul_le_mul_of_nonneg_right (le_abs_self c) h0
    _ ≤ |c| * t₁ := mul_le_mul_of_nonneg_left ht.2 (abs_nonneg c)

theorem continuousOn_spinConjKernel (F : SpinProfile) {R η t₀ t₁ : ℝ} (ht₀ : 0 < t₀) :
    ContinuousOn (fun x : ℝ × ℝ × ℍ × ℍ => spinConjKernel F x.1 x.2.1 x.2.2.1 x.2.2.2)
      (Icc 0 (ellMax R) ×ˢ collarBox R η t₀ t₁) := by
  have hR1 : 0 < max R 1 := lt_max_of_lt_right one_pos
  refine continuousOn_tsum
    (f := fun (n : ℤ) (x : ℝ × ℝ × ℍ × ℍ) => spinConjTerm F x.1 x.2.1 x.2.2.1 x.2.2.2 n)
    (u := fun n => Real.exp (|F.c| * t₁) * (Real.exp t₁ / (4 * π * t₀) *
      latticeWeight (max R 1) n))
    (fun n x hx => (continuousAt_spinConjTerm F n (ht₀.trans_le hx.2.1.1)).continuousWithinAt)
    (((summable_latticeWeight hR1).mul_left _).mul_left _) ?_
  intro n x hx
  obtain ⟨hℓ, ht, ⟨hz, -⟩, ⟨hw, -⟩⟩ := hx
  have ht' : 0 < x.2.1 := ht₀.trans_le ht.1
  refine (norm_spinConjTerm_le F ht' _ _ n).trans ?_
  refine mul_le_mul (exp_mul_le_of_mem ht₀ ht) ?_ (conjTerm_nonneg ht' _ _ n) (Real.exp_pos _).le
  refine (conjTerm_le hℓ.1 (ellMax_mul_le hℓ) ht' (hz.trans (le_max_left _ _))
    (hw.trans (le_max_left _ _)) n).trans ?_
  exact mul_le_mul_of_nonneg_right (timeFactor_le ht₀ ht) (latticeWeight_nonneg _ n)

/-- Heine–Cantor with values in any metric space (the scalar version is
`tendstoUniformlyOn_of_continuousOn_prod`). -/
theorem tendstoUniformlyOn_of_continuousOn_prod' {X β : Type*} [MetricSpace X] [MetricSpace β]
    {K : Set X} (hK : IsCompact K) {ℓ₀ : ℝ} (hℓ₀ : 0 < ℓ₀) {F : ℝ × X → β}
    (hF : ContinuousOn F (Icc 0 ℓ₀ ×ˢ K)) :
    TendstoUniformlyOn (fun ℓ x => F (ℓ, x)) (fun x => F (0, x)) (𝓝[≥] 0) K := by
  have hU := (isCompact_Icc.prod hK).uniformContinuousOn_of_continuous hF
  rw [Metric.uniformContinuousOn_iff] at hU
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hU ε hε
  have hev : ∀ᶠ ℓ in 𝓝[≥] (0 : ℝ), ℓ ∈ Ico 0 (min δ ℓ₀) :=
    Ico_mem_nhdsGE (lt_min hδ hℓ₀)
  filter_upwards [hev] with ℓ hℓ x hx
  refine h (0, x) ⟨⟨le_rfl, hℓ₀.le⟩, hx⟩ (ℓ, x)
    ⟨⟨hℓ.1, hℓ.2.le.trans (min_le_right _ _)⟩, hx⟩ ?_
  rw [Prod.dist_eq, dist_self, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg hℓ.1]
  exact max_lt (hℓ.2.trans_le (min_le_left _ _)) hδ

/-- **Jorgenson (4.13) for `S`**: as `ℓ → 0` the conjugated NS periodization converges to the
parabolic NS periodization, uniformly on `[t₀, t₁] × K_{R,η} × K_{R,η}`. -/
theorem tendstoUniformlyOn_spinConjKernel (F : SpinProfile) {R η t₀ t₁ : ℝ} (hη : 0 < η)
    (ht₀ : 0 < t₀) :
    TendstoUniformlyOn (fun ℓ (p : ℝ × ℍ × ℍ) => spinConjKernel F ℓ p.1 p.2.1 p.2.2)
      (fun p => spinParKernel F p.1 p.2.1 p.2.2) (𝓝[≥] 0) (collarBox R η t₀ t₁) := by
  have h := tendstoUniformlyOn_of_continuousOn_prod' (isCompact_collarBox R hη t₀ t₁)
    (ellMax_pos R) (F := fun x : ℝ × ℝ × ℍ × ℍ => spinConjKernel F x.1 x.2.1 x.2.2.1 x.2.2.2)
    (continuousOn_spinConjKernel F ht₀)
  simpa only [spinConjKernel_zero] using h

theorem tendstoUniformlyOn_spinConjKernel_pos (F : SpinProfile) {R η t₀ t₁ : ℝ} (hη : 0 < η)
    (ht₀ : 0 < t₀) :
    TendstoUniformlyOn (fun ℓ (p : ℝ × ℍ × ℍ) => spinConjKernel F ℓ p.1 p.2.1 p.2.2)
      (fun p => spinParKernel F p.1 p.2.1 p.2.2) (𝓝[>] 0) (collarBox R η t₀ t₁) := by
  have h := tendstoUniformlyOn_spinConjKernel F (R := R) (t₁ := t₁) hη ht₀
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  exact fun ε hε => (h ε hε).filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)

/-- (4.13) for `S` in the original dilation picture, with the gauge factors of `Q_ℓ`:
`σ(Q_ℓ, Q_ℓ⁻¹z) K^S_ℓ(t, Q_ℓ⁻¹ z, Q_ℓ⁻¹ w) conj σ(Q_ℓ, Q_ℓ⁻¹w) → K^S_0(t, z, w)` uniformly. -/
theorem tendstoUniformlyOn_spinHypKernel_gauge (F : SpinProfile) {R η t₀ t₁ : ℝ} (hη : 0 < η)
    (ht₀ : 0 < t₀) :
    TendstoUniformlyOn
      (fun ℓ (p : ℝ × ℍ × ℍ) => spinFactor (conjQ ℓ) ((conjQ ℓ)⁻¹ • p.2.1) *
        spinHypKernel F ℓ p.1 ((conjQ ℓ)⁻¹ • p.2.1) ((conjQ ℓ)⁻¹ • p.2.2) *
          conj (spinFactor (conjQ ℓ) ((conjQ ℓ)⁻¹ • p.2.2)))
      (fun p => spinParKernel F p.1 p.2.1 p.2.2) (𝓝[>] 0) (collarBox R η t₀ t₁) := by
  refine (tendstoUniformlyOn_spinConjKernel_pos F hη ht₀).congr ?_
  filter_upwards [self_mem_nhdsWithin] with ℓ hℓ p _
  have hℓ' : 0 < ℓ := hℓ
  have h := spinConjKernel_conjQ F hℓ' p.1 ((conjQ ℓ)⁻¹ • p.2.1) ((conjQ ℓ)⁻¹ • p.2.2)
  rw [smul_inv_smul, smul_inv_smul] at h
  exact h

/-- Pointwise (4.13) for `S`. -/
theorem tendsto_spinConjKernel (F : SpinProfile) {t : ℝ} (ht : 0 < t) (z w : ℍ) :
    Tendsto (fun ℓ => spinConjKernel F ℓ t z w) (𝓝[>] 0) (𝓝 (spinParKernel F t z w)) := by
  have hmem : (t, z, w) ∈ collarBox (max ‖(z : ℂ)‖ ‖(w : ℂ)‖) (min z.im w.im) t t :=
    ⟨⟨le_rfl, le_rfl⟩, ⟨le_max_left _ _, min_le_left _ _⟩, ⟨le_max_right _ _, min_le_right _ _⟩⟩
  have hU := tendstoUniformlyOn_spinConjKernel_pos F (R := max ‖(z : ℂ)‖ ‖(w : ℂ)‖)
    (η := min z.im w.im) (t₀ := t) (t₁ := t) (lt_min z.im_pos w.im_pos) ht
  have h := hU.tendsto_at hmem
  exact h

/-! ### Small-time near-diagonal uniformity (p. 26, unnumbered) -/

/-- For `|z - w| ≤ 1/4` and uniformly in `ℓ ∈ [0, 1/(4R)]`, the NS periodization differs from the
h-kernel by `O(e^{ct} t^{-1} e^{-δ_R²/(8t)})`. -/
theorem norm_spinConjKernel_sub_le (F : SpinProfile) {ℓ R t : ℝ} (hℓ : 0 ≤ ℓ)
    (hℓR : ℓ * R ≤ 1 / 4) (ht : 0 < t) {z w : ℍ} (hz : ‖(z : ℂ)‖ ≤ R) (hw : ‖(w : ℂ)‖ ≤ R)
    (hzw : ‖(z : ℂ) - w‖ ≤ 1 / 4) :
    ‖spinConjKernel F ℓ t z w - spinKernel F t z w‖ ≤
      Real.exp (F.c * t) * (offFactor t R * ∑' n, latticeWeight R n) := by
  have hS := summable_spinConjTerm F hℓ hℓR ht hz hw
  have hW := (summable_latticeWeight (pos_of_norm_le hz)).mul_left (offFactor t R)
  rw [spinConjKernel, hS.tsum_eq_add_tsum_ite 0, spinConjTerm_zero, add_sub_cancel_left,
    ← tsum_mul_left, ← tsum_mul_left]
  have hle : ∀ n : ℤ, ‖(if n = 0 then 0 else spinConjTerm F ℓ t z w n)‖ ≤
      Real.exp (F.c * t) * (offFactor t R * latticeWeight R n) := by
    intro n
    split_ifs with hn
    · rw [norm_zero]
      exact mul_nonneg (Real.exp_pos _).le
        (mul_nonneg (offFactor_nonneg ht R) (latticeWeight_nonneg R n))
    · exact (norm_spinConjTerm_le F ht z w n).trans (mul_le_mul_of_nonneg_left
        (conjTerm_le_off hℓ hℓR ht hz hw hzw hn) (Real.exp_pos _).le)
  have hW' := hW.mul_left (Real.exp (F.c * t))
  refine (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hW')).trans
    ?_
  exact Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun n => norm_nonneg _) hle hW') hW'

/-- Consequently `‖K^S_ℓ - K^S_0‖ = O(e^{ct} t^{-1} e^{-δ_R²/(8t)})` near the diagonal, uniformly in
`ℓ ∈ [0, 1/(4R)]`. This is the paper's `O(e^{-a/t})` statement in that range. -/
theorem norm_spinConjKernel_sub_spinPar_le (F : SpinProfile) {ℓ R t : ℝ} (hℓ : 0 ≤ ℓ)
    (hℓR : ℓ * R ≤ 1 / 4) (ht : 0 < t) {z w : ℍ} (hz : ‖(z : ℂ)‖ ≤ R) (hw : ‖(w : ℂ)‖ ≤ R)
    (hzw : ‖(z : ℂ) - w‖ ≤ 1 / 4) :
    ‖spinConjKernel F ℓ t z w - spinParKernel F t z w‖ ≤
      2 * (Real.exp (F.c * t) * (offFactor t R * ∑' n, latticeWeight R n)) := by
  have h1 := norm_spinConjKernel_sub_le F hℓ hℓR ht hz hw hzw
  have h0 := norm_spinConjKernel_sub_le F (ℓ := 0) le_rfl (by simp) ht hz hw hzw
  rw [spinConjKernel_zero] at h0
  calc ‖spinConjKernel F ℓ t z w - spinParKernel F t z w‖
      = ‖(spinConjKernel F ℓ t z w - spinKernel F t z w) -
          (spinParKernel F t z w - spinKernel F t z w)‖ := by ring_nf
    _ ≤ ‖spinConjKernel F ℓ t z w - spinKernel F t z w‖ +
          ‖spinParKernel F t z w - spinKernel F t z w‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

end ArithCoh.Jorgenson.ModelHeat
