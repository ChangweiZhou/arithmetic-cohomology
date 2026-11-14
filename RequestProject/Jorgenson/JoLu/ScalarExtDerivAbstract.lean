module

public import RequestProject.Jorgenson.Gluing.ConvergenceBoundsDtN

/-!
# `R′` of a `KerClosedForm`: derivative, Poisson operator, Dirichlet-gap bounds

The λ-derivative theory of `Krein.ClosedForm` (`hasDerivAt_R`, `hsNorm_P_le_of_gap`,
`traceNorm_deriv_R_le_of_gap`) redone for a **`KerClosedForm`** `G` (coercive only on `ker γ`)
whose mass form is an inner product `G.m u v = ⟪ι u, ι v⟫` (`ι : V → H` bounded; for an outside
piece `outsideKerClosedForm`, `ι = πm`). The **Poisson operator** is `kP ι t = ι ∘ E(t)`.

* `KerClosedForm.dtn_sub_of`: `R(t) − R(s) = (t − s) P(s)* P(t)`;
* `KerClosedForm.norm_kP_sub_apply_le`: under a **Dirichlet gap** `δ m(w,w) ≤ q(w,w)` on `ker γ`
  (`δ ≥ 0`; `δ = 0` always holds), `‖P(t) φ − P(s) φ‖ ≤ |t − s| / (t + δ) ‖P(s) φ‖`
  (only the gap on `ker γ` is used, as in `ClosedForm.hsNorm_P_le_of_gap`);
* `KerClosedForm.tendsto_kP`, **`KerClosedForm.hasDerivAt_R_of`**: `R′(t) = P(t)* P(t)`;
* `KerClosedForm.hsNorm_kP_le_of_gap`: `‖P(t)‖_HS ≤ (2 + s/δ) ‖P(s)‖_HS` for all `t > 0`;
* **`KerClosedForm.compress_deriv_R_of_gap`**: for any `Q` with `‖Q‖ ≤ 1`, `Q R′(t) Q` is nuclear
  with `‖Q R′(t) Q‖₁ ≤ (2 + s/δ)² ‖P(s)‖_HS²`, **uniformly in `t > 0`**.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace
open Filter Topology ContinuousLinearMap
open ArithCoh.Jorgenson.Gluing.Nuclear ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.HilbertSchmidt

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.KerForm

namespace KerClosedForm

variable {V B H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (G : KerClosedForm V B) (ι : V →L[ℝ] H)

/-- The Poisson operator `P(t) = ι ∘ E(t)`. -/
def kP (t : ℝ) : B →L[ℝ] H := ι.comp (G.E t)

theorem kP_apply (t : ℝ) (φ : B) : G.kP ι t φ = ι (G.E t φ) := rfl

theorem E_harmonic {t : ℝ} (ht : 0 < t) (φ : B) {v : V} (hv : G.γ v = 0) :
    G.qt t (G.E t φ) v = 0 := by
  rw [G.E_of_pos ht]; exact (G.toKerFormData t ht).ext_harmonic φ hv

theorem E_harmonic' {t : ℝ} (ht : 0 < t) (φ : B) {v : V} (hv : G.γ v = 0) :
    G.qt t v (G.E t φ) = 0 := by
  rw [G.E_of_pos ht]; exact (G.toKerFormData t ht).ext_harmonic' φ hv

theorem qt_sub_qt (t s : ℝ) (u v : V) : G.qt t u v - G.qt s u v = (t - s) * G.m u v := by
  rw [G.qt_apply, G.qt_apply]; ring

theorem γ_E_sub {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (φ : B) :
    G.γ (G.E t φ - G.E s φ) = 0 := by
  rw [map_sub, G.γ_E ht, G.γ_E hs, sub_self]

/-- The zero gap (`q ≥ 0` on `ker γ`). -/
theorem gap_zero : ∀ w, G.γ w = 0 → (0 : ℝ) * G.m w w ≤ G.q w w := fun w hw => by
  rw [zero_mul]; exact G.q_nonneg₀ w hw

variable {G ι}
variable (hι : ∀ u v, G.m u v = ⟪ι u, ι v⟫_ℝ)
include hι

/-- **Exact variation**: `R(t) − R(s) = (t − s) P(s)* P(t)`. -/
theorem dtn_sub_of {t s : ℝ} (ht : 0 < t) (hs : 0 < s) :
    G.R t - G.R s = (t - s) • ((adjoint (G.kP ι s)).comp (G.kP ι t)) := by
  ext φ
  refine ext_inner_right ℝ fun ψ => ?_
  rw [ContinuousLinearMap.sub_apply, inner_sub_left, G.inner_R ht, G.inner_R hs,
    ContinuousLinearMap.smul_apply, real_inner_smul_left, ContinuousLinearMap.comp_apply,
    adjoint_inner_left, kP_apply, kP_apply, ← hι]
  have h1 : G.qt t (G.E t φ) (G.E t ψ) = G.qt t (G.E t φ) (G.E s ψ) := by
    have := G.E_harmonic ht φ (G.γ_E_sub ht hs ψ)
    rw [map_sub] at this
    linarith
  have h3 : G.qt s (G.E t φ) (G.E s ψ) = G.qt s (G.E s φ) (G.E s ψ) := by
    have := G.E_harmonic' hs ψ (G.γ_E_sub ht hs φ)
    rw [map_sub (G.qt s), ContinuousLinearMap.sub_apply] at this
    linarith
  have h4 := G.qt_sub_qt t s (G.E t φ) (G.E s ψ)
  rw [h1, ← h3]
  linarith

/-- **Dirichlet-gap variation of the Poisson operator**: under `δ m(w, w) ≤ q(w, w)` on `ker γ`
(`δ ≥ 0`), `‖P(t) φ − P(s) φ‖ ≤ |t − s| / (t + δ) ‖P(s) φ‖`. -/
theorem norm_kP_sub_apply_le {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ w, G.γ w = 0 → δ * G.m w w ≤ G.q w w) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (φ : B) : ‖G.kP ι t φ - G.kP ι s φ‖ ≤ |t - s| / (t + δ) * ‖G.kP ι s φ‖ := by
  set d := G.E t φ - G.E s φ with hd
  have hγd : G.γ d = 0 := G.γ_E_sub ht hs φ
  have hqdd : G.qt t d d = -((t - s) * G.m (G.E s φ) d) := by
    have e1 : G.qt t d d = G.qt t (G.E t φ) d - G.qt t (G.E s φ) d := by
      rw [hd, map_sub (G.qt t), ContinuousLinearMap.sub_apply]
    have e2 := G.qt_sub_qt t s (G.E s φ) d
    rw [e1, G.E_harmonic ht φ hγd]
    rw [G.E_harmonic hs φ hγd] at e2
    linarith
  have htd : 0 < t + δ := by linarith
  have hιd : G.kP ι t φ - G.kP ι s φ = ι d := by rw [kP_apply, kP_apply, hd, map_sub]
  rw [hιd]
  have hlow : (t + δ) * ‖ι d‖ ^ 2 ≤ G.qt t d d := by
    rw [G.qt_apply, hι d d, real_inner_self_eq_norm_sq]
    have := hgap d hγd
    rw [hι d d, real_inner_self_eq_norm_sq] at this
    nlinarith
  have hup : G.qt t d d ≤ |t - s| * ‖G.kP ι s φ‖ * ‖ι d‖ := by
    rw [hqdd, hι, kP_apply]
    have hi := abs_real_inner_le_norm (ι (G.E s φ)) (ι d)
    calc -((t - s) * ⟪ι (G.E s φ), ι d⟫_ℝ) ≤ |t - s| * |⟪ι (G.E s φ), ι d⟫_ℝ| := by
          rw [← abs_mul]; exact neg_le_abs _
      _ ≤ |t - s| * (‖ι (G.E s φ)‖ * ‖ι d‖) := mul_le_mul_of_nonneg_left hi (abs_nonneg _)
      _ = _ := by ring
  have key : (t + δ) * ‖ι d‖ ≤ |t - s| * ‖G.kP ι s φ‖ := by
    rcases (norm_nonneg (ι d)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]; positivity
    · have := hlow.trans hup
      rw [sq, ← mul_assoc] at this
      exact le_of_mul_le_mul_right this hpos
  calc ‖ι d‖ = ((t + δ) * ‖ι d‖) / (t + δ) := (mul_div_cancel_left₀ _ htd.ne').symm
    _ ≤ (|t - s| * ‖G.kP ι s φ‖) / (t + δ) := div_le_div_of_nonneg_right key htd.le
    _ = _ := by ring

/-- `‖P(t) φ‖ ≤ (1 + |s − t| / (t + δ)) ‖P(s) φ‖` under a Dirichlet gap `δ ≥ 0`. -/
theorem norm_kP_apply_le {δ : ℝ} (hδ : 0 ≤ δ)
    (hgap : ∀ w, G.γ w = 0 → δ * G.m w w ≤ G.q w w) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (φ : B) : ‖G.kP ι t φ‖ ≤ (1 + |s - t| / (t + δ)) * ‖G.kP ι s φ‖ := by
  have h := norm_kP_sub_apply_le hι hδ hgap hs ht φ
  have e : G.kP ι t φ = G.kP ι s φ + (G.kP ι t φ - G.kP ι s φ) := by abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [abs_sub_comm s t]
  linarith

/-- Continuity of the Poisson family at `s > 0` (operator norm). -/
theorem tendsto_kP {s : ℝ} (hs : 0 < s) : Tendsto (G.kP ι) (𝓝 s) (𝓝 (G.kP ι s)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hev : ∀ᶠ t in 𝓝 s, 0 < t := Ioi_mem_nhds hs
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    (g := fun t => |t - s| / (t + 0) * ‖G.kP ι s‖) ?_
  · filter_upwards [hev] with t ht
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun φ => ?_
    rw [ContinuousLinearMap.sub_apply]
    refine (norm_kP_sub_apply_le hι le_rfl (gap_zero G) hs ht φ).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((G.kP ι s).le_opNorm φ) (by positivity)
  · have hc : ContinuousAt (fun t : ℝ => |t - s| / (t + 0) * ‖G.kP ι s‖) s := by
      refine ContinuousAt.mul ?_ continuousAt_const
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hs.ne')
    simpa using hc.tendsto

/-- **`dR/dλ = P* P`** for a `KerClosedForm` with an inner-product mass form. -/
theorem hasDerivAt_R_of {s : ℝ} (hs : 0 < s) :
    HasDerivAt G.R ((adjoint (G.kP ι s)).comp (G.kP ι s)) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hc : Continuous fun T : B →L[ℝ] H => (adjoint (G.kP ι s)).comp T :=
    (compL ℝ B H B (adjoint (G.kP ι s))).continuous
  have hlim : Tendsto (fun t => (adjoint (G.kP ι s)).comp (G.kP ι t)) (𝓝[≠] s)
      (𝓝 ((adjoint (G.kP ι s)).comp (G.kP ι s))) :=
    (hc.tendsto _).comp ((tendsto_kP hι hs).mono_left nhdsWithin_le_nhds)
  refine hlim.congr' ?_
  have hpos : ∀ᶠ t in 𝓝[≠] s, 0 < t :=
    eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hs)
  filter_upwards [hpos, self_mem_nhdsWithin] with t ht hne
  rw [slope_def_module, dtn_sub_of hι ht hs, smul_smul,
    inv_mul_cancel₀ (sub_ne_zero.2 hne), one_smul]

theorem deriv_R_of {s : ℝ} (hs : 0 < s) :
    deriv G.R s = (adjoint (G.kP ι s)).comp (G.kP ι s) :=
  (hasDerivAt_R_of hι hs).deriv

/-- HS at one `s > 0` gives HS at every `t > 0`, with
`‖P(t)‖_HS ≤ (2 + s/δ) ‖P(s)‖_HS` under a Dirichlet gap `δ > 0`. -/
theorem hsNorm_kP_le_of_gap {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ w, G.γ w = 0 → δ * G.m w w ≤ G.q w w) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hP : IsHilbertSchmidt (G.kP ι s)) :
    IsHilbertSchmidt (G.kP ι t) ∧ hsNorm (G.kP ι t) ≤ (2 + s / δ) * hsNorm (G.kP ι s) := by
  set k := 2 + s / δ
  have hk : 0 ≤ k := by positivity
  have hpt : ∀ φ, ‖G.kP ι t φ‖ ≤ k * ‖G.kP ι s φ‖ := fun φ =>
    (norm_kP_apply_le hι hδ.le hgap hs ht φ).trans
      (mul_le_mul_of_nonneg_right (ClosedForm.factor_le hδ hs ht) (norm_nonneg _))
  have hPt : IsHilbertSchmidt (G.kP ι t) := (hP.smul k).of_norm_le fun φ => by
    rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hk]
    exact hpt φ
  refine ⟨hPt, ?_⟩
  set b := stdBasis B
  rw [hsNorm_eq_sqrt_tsum hPt b, hsNorm_eq_sqrt_tsum hP b]
  have hpt2 : ∀ j, ‖G.kP ι t (b j)‖ ^ 2 ≤ k ^ 2 * ‖G.kP ι s (b j)‖ ^ 2 := fun j => by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpt (b j)) 2
  have hsum := (hP.summable_sq b).mul_left (k ^ 2)
  have hle : ∑' j, ‖G.kP ι t (b j)‖ ^ 2 ≤ k ^ 2 * ∑' j, ‖G.kP ι s (b j)‖ ^ 2 := by
    rw [← tsum_mul_left]
    exact (hPt.summable_sq b).tsum_le_tsum hpt2 hsum
  calc Real.sqrt (∑' j, ‖G.kP ι t (b j)‖ ^ 2) ≤ Real.sqrt (k ^ 2 * ∑' j, ‖G.kP ι s (b j)‖ ^ 2) :=
        Real.sqrt_le_sqrt hle
    _ = k * Real.sqrt (∑' j, ‖G.kP ι s (b j)‖ ^ 2) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk]

/-- **The compressed derivative under a Dirichlet gap, uniformly in `t > 0`**: for `‖Q‖ ≤ 1`,
`Q R′(t) Q` is nuclear with `‖Q R′(t) Q‖₁ ≤ (2 + s/δ)² ‖P(s)‖_HS²`; and `R` is differentiable
at `t`. -/
theorem compress_deriv_R_of_gap {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ w, G.γ w = 0 → δ * G.m w w ≤ G.q w w) {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hP : IsHilbertSchmidt (G.kP ι s)) {Q : B →L[ℝ] B} (hQ : ‖Q‖ ≤ 1) :
    DifferentiableAt ℝ G.R t ∧ IsNuclear (Q * deriv G.R t * Q) ∧
      traceNorm (Q * deriv G.R t * Q) ≤ (2 + s / δ) ^ 2 * hsNorm (G.kP ι s) ^ 2 := by
  obtain ⟨hPt, hle⟩ := hsNorm_kP_le_of_gap hι hδ hgap hs ht hP
  have hd := deriv_R_of hι ht
  have hn : IsNuclear (deriv G.R t) := by rw [hd]; exact hPt.isNuclear_adjoint_comp hPt
  have hb : traceNorm (deriv G.R t) ≤ (2 + s / δ) ^ 2 * hsNorm (G.kP ι s) ^ 2 := by
    rw [hd]
    refine (hPt.traceNorm_adjoint_comp_le hPt).trans ?_
    rw [← sq, ← mul_pow]
    exact pow_le_pow_left₀ (hsNorm_nonneg _) hle 2
  refine ⟨(hasDerivAt_R_of hι ht).differentiableAt, ?_, ?_⟩
  · exact (hn.comp_right Q).comp_left Q
  · have h1 : traceNorm (Q * deriv G.R t * Q) ≤ ‖Q‖ * (traceNorm (deriv G.R t) * ‖Q‖) :=
      ((hn.comp_right Q).traceNorm_comp_left_le Q).trans
        (mul_le_mul_of_nonneg_left (hn.traceNorm_comp_right_le Q) (norm_nonneg _))
    have h0 := traceNorm_nonneg (deriv G.R t)
    have h2 : ‖Q‖ * (traceNorm (deriv G.R t) * ‖Q‖) ≤ 1 * (traceNorm (deriv G.R t) * 1) :=
      mul_le_mul hQ (mul_le_mul_of_nonneg_left hQ h0) (by positivity) zero_le_one
    linarith

end KerClosedForm

end ArithCoh.Jorgenson.Gluing.KerForm
