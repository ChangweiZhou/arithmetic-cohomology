module

public import RequestProject.Lattice.Shifted

/-!
# Induced Gaussian quotients (D.03, D.04, D.18, D.19)

We use the parametrization of an integral extension `0 → K → E → W → 0` given in the manuscript:
after choosing an integral splitting, `E = K ⊕ W` as groups, `K` is a full lattice in the
Euclidean space `U = K_ℝ`, `W` is a full lattice in the Euclidean space `Y = W_ℝ` (with the
quotient norm), and there is a real linear map `T : Y → U` such that
`‖(k, w)‖_E² = ‖k - T w‖² + ‖w‖²`.
All statements are proved at an arbitrary temperature `t > 0`.
-/

@[expose] public section

noncomputable section

open Module Submodule Real MeasureTheory
open scoped Classical

namespace ArithCoh

variable {U Y : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The shifted theta function `ϑ_K(x) = ∑_{k ∈ K} e^{-π t ‖k - x‖²}`. -/
def shiftTheta (K : Submodule ℤ U) (t : ℝ) (x : U) : ℝ :=
  ∑' k : K, Real.exp (-π * t * ‖(k : U) - x‖ ^ 2)

/-- **D.03.** The lifting ratio `r_T(w) = ϑ_K(T w) / ϑ_K(0)`. -/
def liftRatio (K : Submodule ℤ U) (T : Y →ₗ[ℝ] U) (t : ℝ) (w : Y) : ℝ :=
  shiftTheta K t (T w) / theta K t

/-- **D.03.** The induced quotient weight, defined intrinsically as the normalized Gaussian mass of
the fibre `q⁻¹(w) = {(k, w) : k ∈ K}`:
`v_q(w) = (∑_{e ∈ q⁻¹(w)} e^{-π t ‖e‖²}) / Θ_K(t)`. -/
def quotWeight (K : Submodule ℤ U) (T : Y →ₗ[ℝ] U) (t : ℝ) (w : Y) : ℝ :=
  (∑' k : K, Real.exp (-π * t * (‖(k : U) - T w‖ ^ 2 + ‖w‖ ^ 2))) / theta K t

/-- The theta function `Θ_E(t) = ∑_{(w, k)} e^{-π t (‖k - T w‖² + ‖w‖²)}` of the middle lattice. -/
def extTheta (K : Submodule ℤ U) (W : Submodule ℤ Y) (T : Y →ₗ[ℝ] U) (t : ℝ) : ℝ :=
  ∑' p : W × K, Real.exp (-π * t * (‖(p.2 : U) - T p.1‖ ^ 2 + ‖(p.1 : Y)‖ ^ 2))

/-- **D.03.** The induced quotient size `D_q(W) = log ∑_{w ∈ W} v_q(w)`. -/
def quotSize (K : Submodule ℤ U) (W : Submodule ℤ Y) (T : Y →ₗ[ℝ] U) (t : ℝ) : ℝ :=
  Real.log (∑' w : W, quotWeight K T t w)

/-- The discrepancy `β_q = log Θ_K + log Θ_W - log Θ_E`. -/
def bostDefect (K : Submodule ℤ U) (W : Submodule ℤ Y) (T : Y →ₗ[ℝ] U) (t : ℝ) : ℝ :=
  Real.log (theta K t) + Real.log (theta W t) - Real.log (extTheta K W T t)

variable (K : Submodule ℤ U) [DiscreteTopology K] [IsZLattice ℝ K]
  (W : Submodule ℤ Y) [DiscreteTopology W] [IsZLattice ℝ W] (T : Y →ₗ[ℝ] U)
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace Y] [BorelSpace Y]

lemma shiftTheta_eq (t : ℝ) (x : U) :
    shiftTheta K t x = ∑' k : K, Real.exp (-π * t * ‖-x + k‖ ^ 2) := by
  unfold shiftTheta
  refine tsum_congr fun k => ?_
  rw [neg_add_eq_sub]

lemma summable_shiftTheta {t : ℝ} (ht : 0 < t) (x : U) :
    Summable fun k : K => Real.exp (-π * t * ‖(k : U) - x‖ ^ 2) := by
  refine (summable_gaussian_shift K ht (-x)).congr fun k => ?_
  rw [neg_add_eq_sub]

lemma shiftTheta_pos {t : ℝ} (ht : 0 < t) (x : U) : 0 < shiftTheta K t x :=
  (summable_shiftTheta K ht x).tsum_pos (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

lemma shiftTheta_le {t : ℝ} (ht : 0 < t) (x : U) : shiftTheta K t x ≤ theta K t := by
  rw [shiftTheta_eq]; exact shifted_theta_le K ht _

lemma shiftTheta_zero (t : ℝ) : shiftTheta K t 0 = theta K t := by
  simp [shiftTheta, theta]

lemma quotWeight_eq {t : ℝ} (w : Y) :
    quotWeight K T t w = Real.exp (-π * t * ‖w‖ ^ 2) * liftRatio K T t w := by
  unfold quotWeight liftRatio shiftTheta
  rw [← mul_div_assoc, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun k => ?_
  rw [← Real.exp_add]; ring_nf

lemma summable_fibre {t : ℝ} (ht : 0 < t) (w : Y) :
    Summable fun k : K => Real.exp (-π * t * (‖(k : U) - T w‖ ^ 2 + ‖w‖ ^ 2)) := by
  refine ((summable_shiftTheta K ht (T w)).mul_left (Real.exp (-π * t * ‖w‖ ^ 2))).congr
    fun k => ?_
  rw [← Real.exp_add]; ring_nf

lemma quotWeight_pos {t : ℝ} (ht : 0 < t) (w : Y) : 0 < quotWeight K T t w := by
  rw [quotWeight_eq, liftRatio]
  have := shiftTheta_pos K ht (T w)
  have := theta_pos K ht
  positivity

lemma liftRatio_le_one {t : ℝ} (ht : 0 < t) (w : Y) : liftRatio K T t w ≤ 1 := by
  rw [liftRatio, div_le_one (theta_pos K ht)]
  exact shiftTheta_le K ht _

lemma quotWeight_le {t : ℝ} (ht : 0 < t) (w : Y) :
    quotWeight K T t w ≤ Real.exp (-π * t * ‖w‖ ^ 2) := by
  rw [quotWeight_eq]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (liftRatio_le_one K T ht w)

lemma quotWeight_zero {t : ℝ} (ht : 0 < t) : quotWeight K T t 0 = 1 := by
  rw [quotWeight_eq, liftRatio, map_zero, shiftTheta_zero, div_self (theta_pos K ht).ne']
  simp

lemma summable_quotWeight {t : ℝ} (ht : 0 < t) :
    Summable fun w : W => quotWeight K T t w :=
  (summable_gaussian W ht).of_nonneg_of_le (fun w => (quotWeight_pos K T ht w).le)
    (fun w => quotWeight_le K T ht w)

lemma one_le_tsum_quotWeight {t : ℝ} (ht : 0 < t) : 1 ≤ ∑' w : W, quotWeight K T t w := by
  have h := (summable_quotWeight K W T ht).le_tsum 0 (fun w _ => (quotWeight_pos K T ht w).le)
  rwa [ZeroMemClass.coe_zero, quotWeight_zero K T ht] at h

lemma tsum_quotWeight_le {t : ℝ} (ht : 0 < t) : ∑' w : W, quotWeight K T t w ≤ theta W t :=
  (summable_quotWeight K W T ht).tsum_le_tsum (fun w => quotWeight_le K T ht w)
    (summable_gaussian W ht)

/-- The disintegration `Θ_E(t) = Θ_K(t) ∑_{w ∈ W} v_q(w)`. -/
lemma extTheta_eq {t : ℝ} (ht : 0 < t) :
    extTheta K W T t = theta K t * ∑' w : W, quotWeight K T t w := by
  set g : W × K → ℝ :=
    fun p => Real.exp (-π * t * (‖(p.2 : U) - T p.1‖ ^ 2 + ‖(p.1 : Y)‖ ^ 2)) with hg
  have hg0 : 0 ≤ g := fun p => (Real.exp_pos _).le
  have hfib : ∀ w : W, Summable fun k : K => g (w, k) := fun w => summable_fibre K T ht w
  have hK := theta_pos K ht
  have hfibsum : ∀ w : W, ∑' k : K, g (w, k) = theta K t * quotWeight K T t w := by
    intro w
    rw [quotWeight, mul_div_cancel₀ _ hK.ne']
  have hsum : Summable g := by
    refine (summable_prod_of_nonneg hg0).2 ⟨hfib, ?_⟩
    simp_rw [hfibsum]
    exact (summable_quotWeight K W T ht).mul_left _
  rw [extTheta, hsum.tsum_prod' hfib]
  simp_rw [hfibsum]
  rw [tsum_mul_left]

lemma extTheta_pos {t : ℝ} (ht : 0 < t) : 0 < extTheta K W T t := by
  rw [extTheta_eq K W T ht]
  have := theta_pos K ht
  have := one_le_tsum_quotWeight K W T ht
  positivity

/-- **D.04 (Gaussian quotient theorem).** At every temperature `t > 0`: the weight `v_q` equals
`e^{-πt‖w‖²} r_T(w)`, is normalized by `v_q(0) = 1`, satisfies `0 < v_q(w) ≤ e^{-πt‖w‖²}` and is
summable; `Θ_E = Θ_K ∑ v_q`; `D_q(W) = log Θ_E - log Θ_K`;
`0 ≤ D_q(W) ≤ min(log Θ_E, log Θ_W)`; and `β_q = log Θ_W - D_q(W) ≥ 0`.
(Positive-definiteness of `v_q` is not formalized.) -/
theorem gaussian_quotient {t : ℝ} (ht : 0 < t) :
    (∀ w : Y, quotWeight K T t w = Real.exp (-π * t * ‖w‖ ^ 2) * liftRatio K T t w) ∧
    quotWeight K T t 0 = 1 ∧
    (∀ w : Y, 0 < quotWeight K T t w ∧ quotWeight K T t w ≤ Real.exp (-π * t * ‖w‖ ^ 2)) ∧
    Summable (fun w : W => quotWeight K T t w) ∧
    extTheta K W T t = theta K t * ∑' w : W, quotWeight K T t w ∧
    quotSize K W T t = Real.log (extTheta K W T t) - Real.log (theta K t) ∧
    (0 ≤ quotSize K W T t ∧
      quotSize K W T t ≤ min (Real.log (extTheta K W T t)) (Real.log (theta W t))) ∧
    (bostDefect K W T t = Real.log (theta W t) - quotSize K W T t ∧ 0 ≤ bostDefect K W T t) := by
  have hK := theta_pos K ht
  have h1 := one_le_tsum_quotWeight K W T ht
  have h2 := tsum_quotWeight_le K W T ht
  have hE := extTheta_eq K W T ht
  have hsize : quotSize K W T t = Real.log (extTheta K W T t) - Real.log (theta K t) := by
    rw [quotSize, hE, Real.log_mul hK.ne' (by linarith)]; ring
  have hsize0 : 0 ≤ quotSize K W T t := Real.log_nonneg h1
  have hsizeW : quotSize K W T t ≤ Real.log (theta W t) :=
    Real.log_le_log (by linarith) h2
  have hKlog := Real.log_nonneg (one_le_theta K ht)
  refine ⟨fun w => quotWeight_eq K T w, quotWeight_zero K T ht,
    fun w => ⟨quotWeight_pos K T ht w, quotWeight_le K T ht w⟩, summable_quotWeight K W T ht,
    hE, hsize, ⟨hsize0, le_min (by linarith) hsizeW⟩, ?_, ?_⟩
  · rw [bostDefect, hsize]; ring
  · rw [bostDefect]; linarith

/-- The Gaussian probability `ν_W(w) = e^{-π t ‖w‖²} / Θ_W(t)`. -/
def gaussProb (W : Submodule ℤ Y) (t : ℝ) (w : Y) : ℝ := Real.exp (-π * t * ‖w‖ ^ 2) / theta W t

lemma summable_gaussProb_mul_liftRatio {t : ℝ} (ht : 0 < t) :
    Summable fun w : W => gaussProb W t w * liftRatio K T t w := by
  refine ((summable_quotWeight K W T ht).div_const (theta W t)).congr fun w => ?_
  rw [quotWeight_eq, gaussProb]; ring

/-- **D.18 (averaged lifting defect).** `β_q = -log E_{w∼ν_W} r_T(w)`.  If `G ⊆ W` has
`ν_W(G) ≥ η > 0` and `r_T ≥ e^{-C}` on `G`, then `β_q ≤ C + log(1/η)`, and consequently
`-log covol(W) ≤ h⁰_θ(E) + C + log(1/η)` (at `t = 1`). -/
theorem average_lifting :
    bostDefect K W T 1 = -Real.log (∑' w : W, gaussProb W 1 w * liftRatio K T 1 w) ∧
    ∀ (G : Set W) (C η : ℝ), 0 < η →
      η ≤ ∑' w : W, G.indicator (fun w => gaussProb W 1 w) w →
      (∀ w ∈ G, Real.exp (-C) ≤ liftRatio K T 1 w) →
      bostDefect K W T 1 ≤ C + Real.log (1 / η) ∧
      -Real.log (ZLattice.covolume W) ≤ Real.log (extTheta K W T 1) + C + Real.log (1 / η) := by
  have ht : (0 : ℝ) < 1 := one_pos
  have hK := theta_pos K ht
  have hW := theta_pos W ht
  have hEpos := extTheta_pos K W T ht
  have hmean : ∑' w : W, gaussProb W 1 w * liftRatio K T 1 w =
      extTheta K W T 1 / (theta K 1 * theta W 1) := by
    have : ∑' w : W, gaussProb W 1 w * liftRatio K T 1 w =
        (∑' w : W, quotWeight K T 1 w) / theta W 1 := by
      rw [← tsum_div_const]
      refine tsum_congr fun w => ?_
      rw [quotWeight_eq, gaussProb]; ring
    rw [this, extTheta_eq K W T ht]
    field_simp
  have hid : bostDefect K W T 1 = -Real.log (∑' w : W, gaussProb W 1 w * liftRatio K T 1 w) := by
    rw [hmean, Real.log_div hEpos.ne' (by positivity), Real.log_mul hK.ne' hW.ne', bostDefect]
    ring
  refine ⟨hid, fun G C η hη hG hr => ?_⟩
  have hprob0 : ∀ w : W, 0 ≤ gaussProb W 1 w := fun w => by
    unfold gaussProb; positivity
  have hr0 : ∀ w : W, 0 ≤ liftRatio K T 1 w := fun w => by
    unfold liftRatio; have := shiftTheta_pos K ht (T w); positivity
  have hsumG : Summable fun w : W => G.indicator (fun w => gaussProb W 1 w) w :=
    ((summable_gaussian W ht).div_const (theta W 1)).of_nonneg_of_le
      (fun w => Set.indicator_nonneg (fun w _ => hprob0 w) w)
      (fun w => by
        unfold Set.indicator
        split_ifs
        · rfl
        · exact hprob0 w)
  have hlow : Real.exp (-C) * η ≤ ∑' w : W, gaussProb W 1 w * liftRatio K T 1 w := by
    calc Real.exp (-C) * η
        ≤ Real.exp (-C) * ∑' w : W, G.indicator (fun w => gaussProb W 1 w) w :=
          mul_le_mul_of_nonneg_left hG (Real.exp_pos _).le
      _ = ∑' w : W, Real.exp (-C) * G.indicator (fun w => gaussProb W 1 w) w := by
          rw [tsum_mul_left]
      _ ≤ ∑' w : W, gaussProb W 1 w * liftRatio K T 1 w := by
          refine (hsumG.mul_left _).tsum_le_tsum (fun w => ?_)
            (summable_gaussProb_mul_liftRatio K W T ht)
          by_cases hw : w ∈ G
          · rw [Set.indicator_of_mem hw, mul_comm]
            exact mul_le_mul_of_nonneg_left (hr w hw) (hprob0 w)
          · rw [Set.indicator_of_notMem hw, mul_zero]
            exact mul_nonneg (hprob0 w) (hr0 w)
  have hbound : bostDefect K W T 1 ≤ C + Real.log (1 / η) := by
    rw [hid]
    have hpos : 0 < Real.exp (-C) * η := by positivity
    have := Real.log_le_log hpos hlow
    rw [Real.log_mul (Real.exp_pos _).ne' hη.ne', Real.log_exp] at this
    rw [one_div, Real.log_inv]
    linarith
  refine ⟨hbound, ?_⟩
  have hRR := (lattice_riemann_roch W).1
  have hh1 : 0 ≤ h1 W := h0_nonneg (dualLattice W)
  have hq := gaussian_quotient K W T ht
  obtain ⟨-, -, -, -, -, -, ⟨-, hsz⟩, ⟨hβ, -⟩⟩ := hq
  have hszE : quotSize K W T 1 ≤ Real.log (extTheta K W T 1) := le_trans hsz (min_le_left _ _)
  rw [h0] at hRR
  linarith

/-- The dual-theta tail `ε_K = ∑_{0 ≠ ξ ∈ K^#} e^{-π‖ξ‖²}`. -/
def dualTail (K : Submodule ℤ U) : ℝ :=
  ∑' ξ : dualLattice K, if ξ = 0 then 0 else Real.exp (-π * 1 * ‖(ξ : U)‖ ^ 2)

/-- **D.19 (dual-theta smoothing implies a small defect).** If `ε_K < 1`, then for every
extension map `T`, `r_T(w) ≥ (1 - ε_K)/(1 + ε_K)` for all `w`, and
`β_q ≤ log((1 + ε_K)/(1 - ε_K))`. -/
theorem smoothing_defect (hε : dualTail K < 1) :
    (∀ w : Y, (1 - dualTail K) / (1 + dualTail K) ≤ liftRatio K T 1 w) ∧
    bostDefect K W T 1 ≤ Real.log ((1 + dualTail K) / (1 - dualTail K)) := by
  set ε := dualTail K with hεdef
  have hs := summable_gaussian (dualLattice K) (inv_pos.mpr one_pos)
  have hs' : Summable fun ξ : dualLattice K => Real.exp (-π * 1 * ‖(ξ : U)‖ ^ 2) := by
    simpa using hs
  have hε0 : 0 ≤ ε := tsum_nonneg fun ξ => by split_ifs <;> positivity
  have hcov := covolume_pos' K
  -- Poisson for the shifted sum and for the theta function
  have hsplit : ∀ f : dualLattice K → ℝ, Summable f →
      ∑' ξ, f ξ = f 0 + ∑' ξ, if ξ = 0 then 0 else f ξ := fun f hf =>
    hf.tsum_eq_add_tsum_ite 0
  have hθ : theta K 1 = (ZLattice.covolume K)⁻¹ * (1 + ε) := by
    rw [theta_poisson K one_pos, Real.one_rpow, one_mul, theta, inv_one]
    rw [hsplit _ hs']
    simp [hεdef, dualTail]
  have hshift : ∀ x : U, (ZLattice.covolume K)⁻¹ * (1 - ε) ≤ shiftTheta K 1 x := by
    intro x
    rw [shiftTheta_eq, poisson_gaussian_shift K one_pos, Real.one_rpow, mul_one, inv_one]
    apply mul_le_mul_of_nonneg_left _ (inv_pos.2 hcov).le
    have hsc : Summable fun ξ : dualLattice K =>
        Real.exp (-π * 1 * ‖(ξ : U)‖ ^ 2) * Real.cos (2 * π * inner ℝ (ξ : U) (-x)) := by
      refine hs'.of_norm_bounded (fun ξ => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    rw [hsplit _ hsc]
    simp only [ZeroMemClass.coe_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero, Real.exp_zero, inner_zero_left, Real.cos_zero, mul_one]
    have hle : -ε ≤ ∑' ξ : dualLattice K, if ξ = 0 then 0 else
        Real.exp (-π * 1 * ‖(ξ : U)‖ ^ 2) * Real.cos (2 * π * inner ℝ (ξ : U) (-x)) := by
      rw [hεdef, dualTail, ← tsum_neg]
      refine Summable.tsum_le_tsum (fun ξ => ?_) ?_ ?_
      · split_ifs
        · simp
        · have := Real.neg_one_le_cos (2 * π * inner ℝ (ξ : U) (-x))
          have := Real.exp_pos (-π * 1 * ‖(ξ : U)‖ ^ 2)
          nlinarith
      · refine hs'.of_norm_bounded (fun ξ => ?_)
        split_ifs
        · simp [(Real.exp_pos _).le]
        · simp
      · refine hs'.of_norm_bounded (fun ξ => ?_)
        split_ifs
        · simp [(Real.exp_pos _).le]
        · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    simp only [mul_one] at hle ⊢
    linarith
  have hr : ∀ w : Y, (1 - ε) / (1 + ε) ≤ liftRatio K T 1 w := by
    intro w
    rw [liftRatio, hθ, le_div_iff₀ (by positivity)]
    have := hshift (T w)
    have hc : 0 < (ZLattice.covolume K)⁻¹ := inv_pos.2 hcov
    calc (1 - ε) / (1 + ε) * ((ZLattice.covolume K)⁻¹ * (1 + ε))
        = (ZLattice.covolume K)⁻¹ * (1 - ε) := by field_simp
      _ ≤ _ := this
  refine ⟨hr, ?_⟩
  have hpos : 0 < (1 - ε) / (1 + ε) := div_pos (by linarith) (by linarith)
  have hmain := (average_lifting K W T).2 Set.univ (-Real.log ((1 - ε) / (1 + ε))) 1 one_pos
    (by
      simp only [Set.indicator_univ]
      have : ∑' w : W, gaussProb W 1 w = 1 := by
        unfold gaussProb
        rw [tsum_div_const]
        exact div_self (theta_pos W one_pos).ne'
      rw [this])
    (fun w _ => by rw [neg_neg, Real.exp_log hpos]; exact hr w)
  have := hmain.1
  rw [div_one, Real.log_one, add_zero] at this
  rw [← Real.log_inv, inv_div] at this
  exact this

end ArithCoh
