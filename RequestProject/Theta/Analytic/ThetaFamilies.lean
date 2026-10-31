module

public import RequestProject.Theta.Analytic.Holomorphic
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Holomorphic families of period matrices (auxiliary for D01)

* `exists_realQuad_lower_near`: a uniform lower bound `λ Σxᵢ²` for `xᵀ(Im Z)x` on a neighbourhood
  of a point `Z₀` with `Im Z₀ > 0`;
* `differentiableAt_riemannTheta_family`: `t ↦ θ(M(t), v(t))` is holomorphic wherever `M, v` are
  holomorphic and `Im M(t) > 0` (θ is holomorphic in the period matrix along complex lines);
* `differentiableOn_det_family`, `differentiableOn_inv_family`: determinants and inverses of
  holomorphic matrix families;
* Siegel space: `im_star_dotProduct_mulVec_pos`, `IsSiegel.det_ne_zero`, `IsSiegel.neg_inv`
  (`Z ↦ -Z⁻¹` preserves the Siegel space).
-/

@[expose] public noncomputable section

open Complex Matrix Filter Topology Set
open scoped Real ComplexConjugate

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

variable {ι : Type*} [Fintype ι]

theorem abs_mul_le_sum_sq (x : ι → ℝ) (i j : ι) : |x i| * |x j| ≤ ∑ k, x k ^ 2 := by
  have h1 : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
    nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
  have h2 : x i ^ 2 ≤ ∑ k, x k ^ 2 :=
    Finset.single_le_sum (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have h3 : x j ^ 2 ≤ ∑ k, x k ^ 2 :=
    Finset.single_le_sum (f := fun k => x k ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  linarith

/-- A uniform positivity bound for `Im Z` near `Z₀`. -/
theorem exists_realQuad_lower_near {Z₀ : Matrix ι ι ℂ} (h : (Z₀.map Complex.im).PosDef) :
    ∃ lam > 0, ∃ δ > 0, ∀ Z : Matrix ι ι ℂ, (∀ i j, ‖Z i j - Z₀ i j‖ < δ) →
      ∀ x : ι → ℝ, lam * ∑ i, x i ^ 2 ≤ realQuad (Z.map Complex.im) x := by
  obtain ⟨lam₀, hlam₀, hY⟩ := exists_uniform_of_posDef h
  set g : ℝ := (Fintype.card ι : ℝ) ^ 2 + 1
  have hg : 0 < g := by positivity
  refine ⟨lam₀ / 2, by positivity, lam₀ / (2 * g), by positivity, fun Z hZ x => ?_⟩
  have hdiff : |realQuad (Z.map Complex.im) x - realQuad (Z₀.map Complex.im) x| ≤
      lam₀ / 2 * ∑ i, x i ^ 2 := by
    have hexp : realQuad (Z.map Complex.im) x - realQuad (Z₀.map Complex.im) x =
        ∑ i, ∑ j, x i * (Z i j - Z₀ i j).im * x j := by
      simp only [realQuad, ← Finset.sum_sub_distrib, Matrix.map_apply, Complex.sub_im]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hexp]
    have hterm : ∀ i j, |x i * (Z i j - Z₀ i j).im * x j| ≤
        lam₀ / (2 * g) * ∑ k, x k ^ 2 := by
      intro i j
      rw [abs_mul, abs_mul, mul_right_comm]
      have him : |(Z i j - Z₀ i j).im| ≤ lam₀ / (2 * g) :=
        (Complex.abs_im_le_norm _).trans (hZ i j).le
      calc |x i| * |x j| * |(Z i j - Z₀ i j).im| ≤ (∑ k, x k ^ 2) * (lam₀ / (2 * g)) :=
            mul_le_mul (abs_mul_le_sum_sq x i j) him (abs_nonneg _)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ = _ := mul_comm _ _
    calc |∑ i, ∑ j, x i * (Z i j - Z₀ i j).im * x j|
        ≤ ∑ i, ∑ j, |x i * (Z i j - Z₀ i j).im * x j| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _i : ι, ∑ _j : ι, lam₀ / (2 * g) * ∑ k, x k ^ 2 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
      _ = (Fintype.card ι : ℝ) ^ 2 * (lam₀ / (2 * g)) * ∑ k, x k ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ lam₀ / 2 * ∑ k, x k ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [hlam₀]
  have := hY x
  have := (abs_le.1 hdiff).1
  linarith

theorem differentiableOn_thetaTerm_family {U : Set ℂ} {M : ℂ → Matrix ι ι ℂ} {v : ℂ → ι → ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun t => M t i j) U)
    (hv : ∀ i, DifferentiableOn ℂ (fun t => v t i) U) (n : ι → ℤ) :
    DifferentiableOn ℂ (fun t => thetaTerm (M t) (v t) n) U := by
  unfold thetaTerm
  refine DifferentiableOn.cexp (DifferentiableOn.add ?_ ?_)
  · exact (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun i _ =>
      DifferentiableOn.fun_sum fun j _ =>
        ((differentiableOn_const _).mul (hM i j)).mul (differentiableOn_const _))
  · exact (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun i _ =>
      (differentiableOn_const _).mul (hv i))

/-- θ is holomorphic along holomorphic families with uniform bounds. -/
theorem differentiableOn_riemannTheta_family {U : Set ℂ} (hU : IsOpen U)
    {M : ℂ → Matrix ι ι ℂ} {v : ℂ → ι → ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun t => M t i j) U)
    (hv : ∀ i, DifferentiableOn ℂ (fun t => v t i) U) {lam : ℝ} (hlam : 0 < lam)
    (hpos : ∀ t ∈ U, ∀ x : ι → ℝ, lam * ∑ i, x i ^ 2 ≤ realQuad ((M t).map Complex.im) x)
    {R : ℝ} (hR : ∀ t ∈ U, ‖v t‖ ≤ R) :
    DifferentiableOn ℂ (fun t => riemannTheta (M t) (v t)) U := by
  unfold riemannTheta
  refine differentiableOn_tsum_of_summable_norm
    (summable_gauss_lin (ι := ι) (a := π * lam) (by positivity) (2 * π * R))
    (fun n => differentiableOn_thetaTerm_family hM hv n) hU fun n t ht => ?_
  refine (norm_thetaTerm_le (hpos t ht) (hR t ht) n).trans_eq ?_
  ring_nf

/-- θ is holomorphic along a holomorphic family, at a point where `Im M > 0`. -/
theorem differentiableAt_riemannTheta_family {U : Set ℂ} (hU : IsOpen U)
    {M : ℂ → Matrix ι ι ℂ} {v : ℂ → ι → ℂ}
    (hM : ∀ i j, DifferentiableOn ℂ (fun t => M t i j) U)
    (hv : ∀ i, DifferentiableOn ℂ (fun t => v t i) U) {t₀ : ℂ} (ht₀ : t₀ ∈ U)
    (hpos : ((M t₀).map Complex.im).PosDef) :
    DifferentiableAt ℂ (fun t => riemannTheta (M t) (v t)) t₀ := by
  obtain ⟨lam, hlam, δ, hδ, hnear⟩ := exists_realQuad_lower_near hpos
  have hMc : ∀ i j, ContinuousAt (fun t => M t i j) t₀ := fun i j =>
    ((hM i j).differentiableAt (hU.mem_nhds ht₀)).continuousAt
  have hvc : ContinuousAt v t₀ := continuousAt_pi.2 fun i =>
    ((hv i).differentiableAt (hU.mem_nhds ht₀)).continuousAt
  have hev : ∀ᶠ t in 𝓝 t₀, (∀ i j, ‖M t i j - M t₀ i j‖ < δ) ∧ ‖v t‖ < ‖v t₀‖ + 1 ∧ t ∈ U := by
    refine (eventually_all.2 fun i => eventually_all.2 fun j => ?_).and
      ((?_ : ∀ᶠ t in 𝓝 t₀, ‖v t‖ < ‖v t₀‖ + 1).and (hU.mem_nhds ht₀))
    · have := ((hMc i j).sub (continuousAt_const :
        ContinuousAt (fun _ : ℂ => M t₀ i j) t₀)).norm
      simpa using this.eventually (gt_mem_nhds (by simpa using hδ))
    · exact hvc.norm.eventually (gt_mem_nhds (by linarith))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hd := differentiableOn_riemannTheta_family (U := Metric.ball t₀ ε) Metric.isOpen_ball
    (fun i j => (hM i j).mono fun t ht => (hball t ht).2.2)
    (fun i => (hv i).mono fun t ht => (hball t ht).2.2) hlam
    (fun t ht => hnear (M t) (hball t ht).1) (R := ‖v t₀‖ + 1)
    (fun t ht => (hball t ht).2.1.le)
  exact hd.differentiableAt (Metric.ball_mem_nhds t₀ hε)

/-! ### Determinants and inverses of holomorphic families -/

variable [DecidableEq ι]

theorem differentiableOn_det_family {U : Set ℂ} {A : ℂ → Matrix ι ι ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) U) :
    DifferentiableOn ℂ (fun t => (A t).det) U := by
  simp_rw [det_apply']
  exact DifferentiableOn.fun_sum fun σ _ => (differentiableOn_const _).mul
    (DifferentiableOn.fun_finset_prod fun i _ => hA (σ i) i)

theorem differentiableOn_inv_family {U : Set ℂ} {A : ℂ → Matrix ι ι ℂ}
    (hA : ∀ i j, DifferentiableOn ℂ (fun t => A t i j) U) (hdet : ∀ t ∈ U, (A t).det ≠ 0)
    (i j : ι) : DifferentiableOn ℂ (fun t => (A t)⁻¹ i j) U := by
  have hadj : DifferentiableOn ℂ (fun t => (A t).adjugate i j) U := by
    simp_rw [adjugate_apply]
    refine differentiableOn_det_family fun k l => ?_
    by_cases hk : k = j
    · subst hk
      simp only [updateRow_self]
      exact differentiableOn_const _
    · simp only [updateRow_ne hk]
      exact hA k l
  have hd := differentiableOn_det_family hA
  have : ∀ t ∈ U, (A t)⁻¹ i j = ((A t).det)⁻¹ * (A t).adjugate i j := fun t _ => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  exact ((hd.inv hdet).mul hadj).congr this

/-! ### Siegel space -/

/-- For `Z` in the Siegel space and `w ≠ 0`, `Im (w* Z w) > 0`. -/
theorem im_star_dotProduct_mulVec_pos {Z : Matrix ι ι ℂ} (hZ : IsSiegel Z) {w : ι → ℂ}
    (hw : w ≠ 0) : 0 < (star w ⬝ᵥ (Z *ᵥ w)).im := by
  set a : ι → ℝ := fun i => (w i).re
  set b : ι → ℝ := fun i => (w i).im
  set Y := Z.map Complex.im
  set X := Z.map Complex.re
  have hX : ∀ i j, X i j = X j i := fun i j => by
    simp only [X, Matrix.map_apply]; rw [← transpose_apply Z j i, hZ.1.eq]
  have hcalc : (star w ⬝ᵥ (Z *ᵥ w)).im = realQuad Y a + realQuad Y b +
      ∑ i, ∑ j, (a i * b j - b i * a j) * X i j := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Complex.im_sum, realQuad,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_im, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, a, b, X, Y, Matrix.map_apply]
    ring
  have hanti : ∑ i, ∑ j, (a i * b j - b i * a j) * X i j = 0 := by
    have h1 : ∑ i, ∑ j, b i * a j * X i j = ∑ i, ∑ j, a i * b j * X i j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hX]; ring
    simp only [sub_mul, Finset.sum_sub_distrib, h1, sub_self]
  rw [hcalc, hanti, add_zero]
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h
    push_neg at h
    apply hw
    funext i
    apply Complex.ext
    · exact congrFun h.1 i
    · exact congrFun h.2 i
  have hY := hZ.2
  have ha : 0 ≤ realQuad Y a := by
    rw [realQuad_eq_dotProduct]; exact hY.posSemidef.dotProduct_mulVec_nonneg a
  have hb : 0 ≤ realQuad Y b := by
    rw [realQuad_eq_dotProduct]; exact hY.posSemidef.dotProduct_mulVec_nonneg b
  rcases hab with h | h
  · have : 0 < realQuad Y a := by rw [realQuad_eq_dotProduct]; exact hY.dotProduct_mulVec_pos h
    linarith
  · have : 0 < realQuad Y b := by rw [realQuad_eq_dotProduct]; exact hY.dotProduct_mulVec_pos h
    linarith

theorem IsSiegel.det_ne_zero {Z : Matrix ι ι ℂ} (hZ : IsSiegel Z) : Z.det ≠ 0 := by
  intro h
  obtain ⟨w, hw, hZw⟩ := exists_mulVec_eq_zero_iff.2 h
  have := im_star_dotProduct_mulVec_pos hZ hw
  rw [hZw, dotProduct_zero, Complex.zero_im] at this
  exact lt_irrefl _ this

/-- `Z ↦ -Z⁻¹` preserves the Siegel space. -/
theorem IsSiegel.neg_inv {Z : Matrix ι ι ℂ} (hZ : IsSiegel Z) : IsSiegel (-Z⁻¹) := by
  have hu : IsUnit Z.det := (hZ.det_ne_zero).isUnit
  have hsymm : (-Z⁻¹).IsSymm := by
    rw [Matrix.IsSymm, transpose_neg, transpose_nonsing_inv, hZ.1.eq]
  refine ⟨hsymm, ?_⟩
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · change ((-Z⁻¹).map Complex.im)ᴴ = _
    rw [conjTranspose_eq_transpose_of_trivial, ← transpose_map, hsymm.eq]
  set xc : ι → ℂ := fun i => (x i : ℂ)
  set u := Z⁻¹ *ᵥ xc
  have hZu : Z *ᵥ u = xc := by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  have hu0 : u ≠ 0 := by
    intro h0
    have hxc : xc = 0 := by rw [← hZu, h0, mulVec_zero]
    apply hx
    funext i
    have := congrFun hxc i
    simpa [xc] using this
  have hpos := im_star_dotProduct_mulVec_pos hZ hu0
  rw [hZu] at hpos
  -- `xᵀ Im(-Z⁻¹) x = Im(-x ⬝ u) = Im(star u ⬝ x)`
  have hkey : star x ⬝ᵥ ((-Z⁻¹).map Complex.im *ᵥ x) = (star u ⬝ᵥ xc).im := by
    have hu' : ∀ i, (u i).im = ∑ j, (Z⁻¹ i j).im * x j := fun i => by
      simp [u, xc, mulVec, dotProduct, Complex.im_sum, Complex.mul_im]
    have hR : (star u ⬝ᵥ xc).im = ∑ i, -((u i).im * x i) := by
      simp [dotProduct, Complex.im_sum, Complex.mul_im, xc]
    rw [hR]
    simp only [star_trivial, dotProduct, mulVec, Matrix.map_apply, Matrix.neg_apply,
      Complex.neg_im, hu', Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hkey]
  exact hpos

end ArithCoh.Theta
