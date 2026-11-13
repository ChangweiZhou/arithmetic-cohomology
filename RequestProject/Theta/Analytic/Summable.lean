module

public import RequestProject.Theta.Core.Theta
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-!
# Summability of the Riemann theta series (milestone T1)

If `Im Ω` is positive definite, the theta series converges absolutely, with a summable
majorant uniform on bounded (in particular compact) sets of `z`, also after multiplying the
terms by `exp(B Σ |nᵢ|)` (which is what the derivative bound in `Holomorphic.lean` needs).

The Gaussian lemmas `summable_gauss_int`, `summable_gauss_fin`, `summable_gauss`,
`realQuad_smul`, `continuous_realQuad` and `exists_uniform_of_pos` are copied, with
attribution, from Jorgenson's Mathlib-only file
`RequestProject/Jorgenson/ForwardRiemannThetaDegeneration.lean` (origin/jorgenson/branch,
namespace `ArithCoh.Jorgenson.Theta`, where `realQuad` is called `quad`).
-/

@[expose] public noncomputable section

open Complex Filter Topology Set Matrix
open scoped Real

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

/-! ### Gaussian sums (copied from Jorgenson's `ForwardRiemannThetaDegeneration`) -/

/-- Gaussian summability on ℤ. (Jorgenson) -/
theorem summable_gauss_int {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℤ => Real.exp (-c * (n : ℝ) ^ 2) := by
  have h := ((summable_jacobiTheta₂_term_iff 0 (((c / π : ℝ) : ℂ) * I)).mpr
    (by simp; positivity)).norm
  refine h.congr fun n => ?_
  rw [norm_jacobiTheta₂_term]
  congr 1
  simp only [mul_im, ofReal_re, I_im, mul_one, ofReal_im, I_re, mul_zero, add_zero, zero_im]
  field_simp
  ring

/-- Gaussian summability on ℤ^k. (Jorgenson) -/
theorem summable_gauss_fin {c : ℝ} (hc : 0 < c) :
    ∀ k : ℕ, Summable fun n : Fin k → ℤ => Real.exp (-c * ∑ i, ((n i : ℤ) : ℝ) ^ 2)
  | 0 => Summable.of_finite
  | k + 1 => by
    have ih := summable_gauss_fin hc k
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => ℤ).summable_iff]
    have h := (summable_gauss_int hc).mul_of_nonneg ih (fun _ => (Real.exp_pos _).le)
      (fun _ => (Real.exp_pos _).le)
    refine h.congr fun p => ?_
    simp only [Function.comp_apply, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ, ← Real.exp_add]
    ring_nf

variable {ι : Type*} [Fintype ι]

/-- Gaussian summability on ℤ^ι. (Jorgenson) -/
theorem summable_gauss {c : ℝ} (hc : 0 < c) :
    Summable fun n : ι → ℤ => Real.exp (-c * ∑ i, ((n i : ℤ) : ℝ) ^ 2) := by
  let e : (ι → ℤ) ≃ (Fin (Fintype.card ι) → ℤ) :=
    (Fintype.equivFin ι).arrowCongr (Equiv.refl ℤ)
  rw [← e.symm.summable_iff]
  refine (summable_gauss_fin hc _).congr fun n => ?_
  simp only [Function.comp_apply, e, Equiv.arrowCongr_symm, Equiv.arrowCongr_apply,
    Equiv.refl_symm, Equiv.coe_refl, id_eq, Equiv.symm_symm]
  congr 2
  exact (Equiv.sum_comp (Fintype.equivFin ι) (fun j => ((n j : ℤ) : ℝ) ^ 2)).symm

/-- The real quadratic form `xᵀ Y x` (Jorgenson's `quad`). -/
def realQuad (Y : Matrix ι ι ℝ) (x : ι → ℝ) : ℝ := ∑ i, ∑ j, x i * Y i j * x j

theorem realQuad_smul (Y : Matrix ι ι ℝ) (r : ℝ) (x : ι → ℝ) :
    realQuad Y (r • x) = r ^ 2 * realQuad Y x := by
  simp only [realQuad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem continuous_realQuad (Y : Matrix ι ι ℝ) : Continuous (realQuad Y) := by
  unfold realQuad
  fun_prop

/-- A positive definite real form dominates a Gaussian (compactness of the sphere).
(Jorgenson) -/
theorem exists_uniform_of_pos (Y : Matrix ι ι ℝ) (hY : ∀ x, x ≠ 0 → 0 < realQuad Y x) :
    ∃ lam > 0, ∀ x, lam * ∑ i, x i ^ 2 ≤ realQuad Y x := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun x => by simp [realQuad]⟩
  have hK : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere _ _
  obtain ⟨u0, hu0⟩ : (Metric.sphere (0 : ι → ℝ) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn ⟨u0, hu0⟩ (continuous_realQuad Y).continuousOn
  have hu1 : ‖u‖ = 1 := by simpa using hu
  have hc : 0 < realQuad Y u := hY u (by rintro rfl; simp at hu1)
  refine ⟨realQuad Y u / Fintype.card ι, by positivity, fun x => ?_⟩
  by_cases hx : x = 0
  · subst hx; simp [realQuad]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hv : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : ι → ℝ) 1 := by
    simp [norm_smul, hn.ne']
  have h1 := hmin hv
  simp only [mem_setOf_eq] at h1
  rw [realQuad_smul] at h1
  have h2 : realQuad Y u * ‖x‖ ^ 2 ≤ realQuad Y x := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖x‖)
    rwa [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul, mul_comm] at this
  have h3 : ∑ i, x i ^ 2 ≤ Fintype.card ι * ‖x‖ ^ 2 := by
    have : ∑ i, x i ^ 2 ≤ ∑ _i : ι, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (by simpa using norm_le_pi_norm x i) 2
    simpa using this
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  calc realQuad Y u / Fintype.card ι * ∑ i, x i ^ 2
      ≤ realQuad Y u / Fintype.card ι * (Fintype.card ι * ‖x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = realQuad Y u * ‖x‖ ^ 2 := by field_simp
    _ ≤ realQuad Y x := h2

/-! ### Gaussian with a linear term -/

private theorem lin_le_sq {a b s : ℝ} (ha : 0 < a) :
    b * s ≤ a / 2 * s ^ 2 + b ^ 2 / (2 * a) := by
  have h : 0 ≤ (a * s - b) ^ 2 / (2 * a) := by positivity
  have e : (a * s - b) ^ 2 / (2 * a) = a / 2 * s ^ 2 + b ^ 2 / (2 * a) - b * s := by
    field_simp
    ring
  linarith

/-- `exp(-a Σ nᵢ² + b Σ |nᵢ|)` is summable over ℤ^ι for `a > 0`. -/
theorem summable_gauss_lin {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Summable fun n : ι → ℤ =>
      Real.exp (-a * ∑ i, ((n i : ℤ) : ℝ) ^ 2 + b * ∑ i, |((n i : ℤ) : ℝ)|) := by
  refine ((summable_gauss (ι := ι) (c := a / 2) (by positivity)).mul_left
    (Real.exp (Fintype.card ι * (b ^ 2 / (2 * a))))).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le) fun n => ?_
  rw [← Real.exp_add, Real.exp_le_exp]
  have h : ∀ i, b * |((n i : ℤ) : ℝ)| ≤ a / 2 * ((n i : ℤ) : ℝ) ^ 2 + b ^ 2 / (2 * a) := by
    intro i
    have := lin_le_sq (b := b) (s := |((n i : ℤ) : ℝ)|) ha
    rwa [sq_abs] at this
  have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hs
  nlinarith

/-! ### The norm of a theta term -/

/-- `realQuad` on a real vector is the dot product appearing in `Matrix.PosDef`. -/
theorem realQuad_eq_dotProduct (Y : Matrix ι ι ℝ) (x : ι → ℝ) :
    realQuad Y x = star x ⬝ᵥ (Y *ᵥ x) := by
  simp [realQuad, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

/-- A positive definite `Im Ω` dominates a Gaussian. -/
theorem exists_uniform_of_posDef {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef) :
    ∃ lam > 0, ∀ x : ι → ℝ, lam * ∑ i, x i ^ 2 ≤ realQuad (Ω.map Complex.im) x :=
  exists_uniform_of_pos _ fun x hx => by
    rw [realQuad_eq_dotProduct]
    exact hΩ.dotProduct_mulVec_pos hx

/-- `‖exp(πi nᵀΩn + 2πi nᵀz)‖ = exp(-π nᵀ(Im Ω)n - 2π nᵀ Im z)`. -/
theorem norm_thetaTerm (Ω : Matrix ι ι ℂ) (z : ι → ℂ) (n : ι → ℤ) :
    ‖thetaTerm Ω z n‖ = Real.exp (-π * realQuad (Ω.map Complex.im) (fun i => (n i : ℝ)) -
      2 * π * ∑ i, (n i : ℝ) * (z i).im) := by
  rw [thetaTerm, Complex.norm_exp]
  congr 1
  have h1 : ∀ w : ℂ, (π * I * w).re = -π * w.im := fun w => by
    simp [mul_re, mul_im]
  have h2 : ∀ w : ℂ, (2 * π * I * w).re = -(2 * π) * w.im := fun w => by
    simp [mul_re, mul_im]
  rw [add_re, h1, h2, realQuad]
  simp only [im_sum, Matrix.map_apply]
  have h3 : ∀ i j, ((n i : ℂ) * Ω i j * (n j : ℂ)).im = (n i : ℝ) * (Ω i j).im * (n j : ℝ) :=
    fun i j => by simp [mul_im, mul_re]
  have h4 : ∀ i, ((n i : ℂ) * z i).im = (n i : ℝ) * (z i).im := fun i => by
    simp [mul_im]
  simp only [h3, h4]
  ring

/-- The basic estimate: for `‖z‖ ≤ R`,
`‖θ-term‖ ≤ exp(-π λ Σ nᵢ² + 2πR Σ |nᵢ|)`. -/
theorem norm_thetaTerm_le {Ω : Matrix ι ι ℂ} {lam : ℝ}
    (hY : ∀ x : ι → ℝ, lam * ∑ i, x i ^ 2 ≤ realQuad (Ω.map Complex.im) x)
    {R : ℝ} {z : ι → ℂ} (hz : ‖z‖ ≤ R) (n : ι → ℤ) :
    ‖thetaTerm Ω z n‖ ≤
      Real.exp (-(π * lam) * ∑ i, ((n i : ℤ) : ℝ) ^ 2 + 2 * π * R * ∑ i, |((n i : ℤ) : ℝ)|) := by
  rw [norm_thetaTerm, Real.exp_le_exp]
  have hq := hY fun i => (n i : ℝ)
  have hlin : -(∑ i, (n i : ℝ) * (z i).im) ≤ R * ∑ i, |((n i : ℤ) : ℝ)| := by
    rw [← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hzi : |(z i).im| ≤ R :=
      (Complex.abs_im_le_norm _).trans ((norm_le_pi_norm z i).trans hz)
    have := neg_abs_le ((n i : ℝ) * (z i).im)
    rw [abs_mul] at this
    nlinarith [abs_nonneg ((n i : ℤ) : ℝ), abs_nonneg (z i).im]
  nlinarith [Real.pi_pos]

/-- Uniform majorant on `‖z‖ ≤ R`, also after multiplying by `exp(B Σ |nᵢ|)`. -/
theorem exists_summable_bound {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef) (R B : ℝ) :
    ∃ u : (ι → ℤ) → ℝ, Summable u ∧ ∀ z : ι → ℂ, ‖z‖ ≤ R → ∀ n,
      Real.exp (B * ∑ i, |((n i : ℤ) : ℝ)|) * ‖thetaTerm Ω z n‖ ≤ u n := by
  obtain ⟨lam, hlam, hY⟩ := exists_uniform_of_posDef hΩ
  refine ⟨_, summable_gauss_lin (ι := ι) (a := π * lam) (by positivity) (2 * π * R + B),
    fun z hz n => ?_⟩
  have h := norm_thetaTerm_le hY hz n
  calc Real.exp (B * ∑ i, |((n i : ℤ) : ℝ)|) * ‖thetaTerm Ω z n‖
      ≤ Real.exp (B * ∑ i, |((n i : ℤ) : ℝ)|) * Real.exp (-(π * lam) * ∑ i, ((n i : ℤ) : ℝ) ^ 2 +
          2 * π * R * ∑ i, |((n i : ℤ) : ℝ)|) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- Summable majorant uniform on `‖z‖ ≤ R`. -/
theorem exists_summable_bound_ball {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    (R : ℝ) : ∃ u : (ι → ℤ) → ℝ, Summable u ∧ ∀ z : ι → ℂ, ‖z‖ ≤ R → ∀ n,
      ‖thetaTerm Ω z n‖ ≤ u n := by
  obtain ⟨u, hu, h⟩ := exists_summable_bound hΩ R 0
  exact ⟨u, hu, fun z hz n => by simpa using h z hz n⟩

/-- **Summability**, locally uniformly: a summable majorant on every compact set. -/
theorem summable_thetaTerm_uniformOn_compact {Ω : Matrix ι ι ℂ}
    (hΩ : (Ω.map Complex.im).PosDef) {K : Set (ι → ℂ)} (hK : IsCompact K) :
    ∃ u : (ι → ℤ) → ℝ, Summable u ∧ ∀ z ∈ K, ∀ n, ‖thetaTerm Ω z n‖ ≤ u n := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  obtain ⟨u, hu, h⟩ := exists_summable_bound_ball hΩ R
  exact ⟨u, hu, fun z hz n => h z (hR z hz) n⟩

/-- **Summability** of the theta series (absolute). -/
theorem summable_norm_thetaTerm {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    (z : ι → ℂ) : Summable fun n => ‖thetaTerm Ω z n‖ := by
  obtain ⟨u, hu, h⟩ := exists_summable_bound_ball hΩ ‖z‖
  exact hu.of_nonneg_of_le (fun _ => norm_nonneg _) (h z le_rfl)

/-- **Summability** of the theta series. -/
theorem summable_thetaTerm {Ω : Matrix ι ι ℂ} (hΩ : (Ω.map Complex.im).PosDef)
    (z : ι → ℂ) : Summable (thetaTerm Ω z) :=
  (summable_norm_thetaTerm hΩ z).of_norm

/-- The partial sums converge to θ uniformly on every compact set. -/
theorem tendstoUniformlyOn_riemannTheta {Ω : Matrix ι ι ℂ}
    (hΩ : (Ω.map Complex.im).PosDef) {K : Set (ι → ℂ)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun (s : Finset (ι → ℤ)) z => ∑ n ∈ s, thetaTerm Ω z n)
      (riemannTheta Ω) atTop K := by
  obtain ⟨u, hu, h⟩ := summable_thetaTerm_uniformOn_compact hΩ hK
  exact tendstoUniformlyOn_tsum hu fun n z hz => h z hz n

end ArithCoh.Theta
