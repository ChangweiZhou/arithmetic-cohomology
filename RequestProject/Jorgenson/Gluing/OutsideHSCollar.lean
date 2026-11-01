module

public import RequestProject.Jorgenson.Gluing.OutsideHSMode
public import RequestProject.Jorgenson.Gluing.HilbertSchmidtAnnulus
public import RequestProject.Jorgenson.Gluing.CollarDtNDensityTrunc

/-!
# One-sided collar lower bounds on the annulus energy space `Va` (B6 / `hdd`, T1)

On a collar `Va τ L` (`L > 0`) and for `μ > 0`, the energy `q_μ(u) = qVa u u + μ mVa u u`
controls the `n`-th trace coordinate at **one** end, with the other end free:

* `collar_lower_snd`: `2π · ¼ lowR κ ν L · ⟪b_{(1,n,r)}, γ u⟫² / w_ν ≤ q_μ(u)`
  (cut circle at `s = L`);
* `collar_lower_fst`: `2π · ¼ lowL κ ν L · ⟪b_{(0,n,r)}, γ u⟫² / w_ν ≤ q_μ(u)`
  (cut circle at `s = 0`),

`ν = n + τ`, `κ = collarKappa ν μ`, `b = twoVec`. Proof: on the graph, Parseval
(`hasSum_modeEnergy`) and the one-sided calibration bounds (`modeEnergy_ge_right/left`); then
closure (`Va_induction`).
-/

@[expose] public noncomputable section

open scoped Real Topology Interval InnerProductSpace
open Set MeasureTheory Filter intervalIntegral
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.HilbertSchmidt

namespace ArithCoh.Jorgenson.Gluing.CollarDtN

theorem abs_lt_collarKappa (ν : ℝ) {μ : ℝ} (hμ : 0 < μ) : |ν| < collarKappa ν μ := by
  unfold collarKappa
  rw [Real.lt_sqrt (abs_nonneg ν), sq_abs]
  linarith

theorem lowR_nonneg {κ ν L : ℝ} (hν : |ν| < κ) (hL : 0 ≤ L) : 0 ≤ lowR κ ν L := by
  have hk : 0 < κ := lt_of_le_of_lt (abs_nonneg ν) hν
  have hA := calibA_pos hν
  have h0 := calibP_calibA_zero hν
  unfold lowR calibP at *
  rw [mul_zero, Real.exp_zero, mul_one] at h0
  have he : 1 ≤ Real.exp (2 * κ * L) := Real.one_le_exp (by positivity)
  have : 2 * κ / (calibA κ ν * Real.exp (2 * κ * L) + 1) ≤ 2 * κ / (calibA κ ν + 1) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)
  linarith

theorem lowL_nonneg {κ ν L : ℝ} (hν : |ν| < κ) (hL : 0 ≤ L) : 0 ≤ lowL κ ν L := by
  have hk : 0 < κ := lt_of_le_of_lt (abs_nonneg ν) hν
  have hA := calibA_pos hν
  have h0 := calibP_calibA_zero hν
  unfold lowL calibP at *
  rw [mul_zero, Real.exp_zero, mul_one] at h0 ⊢
  have he : Real.exp (-(2 * κ * L)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have : 2 * κ / (calibA κ ν + 1) ≤ 2 * κ / (calibA κ ν * Real.exp (-(2 * κ * L)) + 1) :=
    div_le_div_of_nonneg_left (by positivity)
      (by have := Real.exp_pos (-(2 * κ * L)); positivity) (by nlinarith)
  linarith

theorem coordOf_sq_le (r : Bool) (z : ℂ) : coordOf r z ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  cases r <;> simp [coordOf] <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im]

theorem modeEnergy_nonneg' {ν μ L : ℝ} (hL : 0 ≤ L) (hμ : 0 ≤ μ) (g g' : ℝ → ℂ) :
    0 ≤ modeEnergy ν μ L g g' := by
  unfold modeEnergy
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..L, ‖g' t - (ν : ℂ) * g t‖ ^ 2 :=
    integral_nonneg hL fun _ _ => by positivity
  have h2 : 0 ≤ ∫ t in (0 : ℝ)..L, ‖g t‖ ^ 2 := integral_nonneg hL fun _ _ => by positivity
  positivity

/-- The squared `b_k`-coordinate of a trace sequence bounds `w ‖gₙ‖²`. -/
theorem coord_traceSeq_sq_le (τ : ℝ) (G : ℝ → ℝ → ℂ) (s : ℝ) (n : ℤ) (r : Bool) :
    coordOf r (traceSeq τ G s n) ^ 2 / traceWeight ((n : ℝ) + τ) ≤ ‖cylMode τ G n s‖ ^ 2 := by
  have hw := traceWeight_pos ((n : ℝ) + τ)
  rw [div_le_iff₀ hw]
  refine (coordOf_sq_le r _).trans (le_of_eq ?_)
  rw [traceSeq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt hw.le]
  ring

section Lower

variable {τ L μ : ℝ}

/-- Parseval lower bound on the graph: one mode of the cylinder energy. -/
theorem modeEnergy_le_qt_ΦVa (hL : 0 < L) (hμ : 0 < μ) (p : cylSub τ L) (n : ℤ) :
    2 * π * modeEnergy ((n : ℝ) + τ) μ L (cylMode τ p.1.1 n) (cylMode τ p.1.2.1 n) ≤
      qVa τ L (ΦVa τ L p) (ΦVa τ L p) + μ * mVa τ L (ΦVa τ L p) (ΦVa τ L p) := by
  rw [qt_ΦVa hL.le]
  obtain ⟨a, b, ha, -, -, hb, hG⟩ := cylSub_adm p
  have hS := hasSum_modeEnergy hG hL.le ha hb hμ.le
  have h1 := le_hasSum hS n fun m _ => modeEnergy_nonneg' hL.le hμ.le _ _
  have hπ : 0 < 2 * π := by positivity
  calc 2 * π * modeEnergy ((n : ℝ) + τ) μ L (cylMode τ p.1.1 n) (cylMode τ p.1.2.1 n)
      ≤ 2 * π * ((2 * π)⁻¹ * cylEnergy μ L p.1.1 p.1.2.1 p.1.2.2) :=
        mul_le_mul_of_nonneg_left h1 hπ.le
    _ = _ := by field_simp

/-- **One-sided collar lower bound, cut at `s = L`.** -/
theorem collar_lower_snd (hL : 0 < L) (hμ : 0 < μ) (n : ℤ) (r : Bool) (u : Va τ L) :
    2 * π * (1 / 4 * lowR (collarKappa ((n : ℝ) + τ) μ) ((n : ℝ) + τ) L) *
        (⟪twoVec (1, n, r), γVa τ L u⟫_ℝ ^ 2 / traceWeight ((n : ℝ) + τ)) ≤
      qVa τ L u u + μ * mVa τ L u u := by
  set ν : ℝ := (n : ℝ) + τ
  set κ := collarKappa ν μ
  have hν := abs_lt_collarKappa ν hμ
  have hκ := collarKappa_sq ν hμ.le
  have hlow := lowR_nonneg hν hL.le
  refine Va_induction τ L (P := fun k => 2 * π * (1 / 4 * lowR κ ν L) *
    (⟪twoVec (1, n, r), πγ τ L k⟫_ℝ ^ 2 / traceWeight ν) ≤
    ⟪πq τ L k, πq τ L k⟫_ℝ + μ * ⟪πm τ L k, πm τ L k⟫_ℝ) ?_ (fun p => ?_) u
  · refine isClosed_le ?_ ?_
    · exact continuous_const.mul ((((continuous_const.inner (πγ τ L).continuous)).pow 2).div_const _)
    · exact ((πq τ L).continuous.inner (πq τ L).continuous).add
        (continuous_const.mul ((πm τ L).continuous.inner (πm τ L).continuous))
  · change 2 * π * (1 / 4 * lowR κ ν L) * (⟪twoVec (1, n, r), γD τ L p⟫_ℝ ^ 2 / traceWeight ν) ≤
      qVa τ L (ΦVa τ L p) (ΦVa τ L p) + μ * mVa τ L (ΦVa τ L p) (ΦVa τ L p)
    refine le_trans ?_ (modeEnergy_le_qt_ΦVa hL hμ p n)
    obtain ⟨a, b, ha, -, -, hb, hG⟩ := cylSub_adm p
    have hC := cylMode_C1_Icc hG hL.le ha hb n
    have hm := modeEnergy_ge_right hL.le hκ hν hC.1 hC.2
    have hc : ⟪twoVec (1, n, r), γD τ L p⟫_ℝ = coordOf r (traceSeq τ p.1.1 L n) := by
      rw [inner_twoVec]; rfl
    have hq := coord_traceSeq_sq_le τ p.1.1 L n r
    rw [hc]
    have hπ : 0 ≤ 2 * π := by positivity
    calc 2 * π * (1 / 4 * lowR κ ν L) * (coordOf r (traceSeq τ p.1.1 L n) ^ 2 / traceWeight ν)
        ≤ 2 * π * (1 / 4 * lowR κ ν L) * ‖cylMode τ p.1.1 n L‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 2 * π * (1 / 4 * (lowR κ ν L * ‖cylMode τ p.1.1 n L‖ ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hπ

/-- **One-sided collar lower bound, cut at `s = 0`.** -/
theorem collar_lower_fst (hL : 0 < L) (hμ : 0 < μ) (n : ℤ) (r : Bool) (u : Va τ L) :
    2 * π * (1 / 4 * lowL (collarKappa ((n : ℝ) + τ) μ) ((n : ℝ) + τ) L) *
        (⟪twoVec (0, n, r), γVa τ L u⟫_ℝ ^ 2 / traceWeight ((n : ℝ) + τ)) ≤
      qVa τ L u u + μ * mVa τ L u u := by
  set ν : ℝ := (n : ℝ) + τ
  set κ := collarKappa ν μ
  have hν := abs_lt_collarKappa ν hμ
  have hκ := collarKappa_sq ν hμ.le
  have hlow := lowL_nonneg hν hL.le
  refine Va_induction τ L (P := fun k => 2 * π * (1 / 4 * lowL κ ν L) *
    (⟪twoVec (0, n, r), πγ τ L k⟫_ℝ ^ 2 / traceWeight ν) ≤
    ⟪πq τ L k, πq τ L k⟫_ℝ + μ * ⟪πm τ L k, πm τ L k⟫_ℝ) ?_ (fun p => ?_) u
  · refine isClosed_le ?_ ?_
    · exact continuous_const.mul ((((continuous_const.inner (πγ τ L).continuous)).pow 2).div_const _)
    · exact ((πq τ L).continuous.inner (πq τ L).continuous).add
        (continuous_const.mul ((πm τ L).continuous.inner (πm τ L).continuous))
  · change 2 * π * (1 / 4 * lowL κ ν L) * (⟪twoVec (0, n, r), γD τ L p⟫_ℝ ^ 2 / traceWeight ν) ≤
      qVa τ L (ΦVa τ L p) (ΦVa τ L p) + μ * mVa τ L (ΦVa τ L p) (ΦVa τ L p)
    refine le_trans ?_ (modeEnergy_le_qt_ΦVa hL hμ p n)
    obtain ⟨a, b, ha, -, -, hb, hG⟩ := cylSub_adm p
    have hC := cylMode_C1_Icc hG hL.le ha hb n
    have hm := modeEnergy_ge_left hL.le hκ hν hC.1 hC.2
    have hc : ⟪twoVec (0, n, r), γD τ L p⟫_ℝ = coordOf r (traceSeq τ p.1.1 0 n) := by
      rw [inner_twoVec]; rfl
    have hq := coord_traceSeq_sq_le τ p.1.1 0 n r
    rw [hc]
    have hπ : 0 ≤ 2 * π := by positivity
    calc 2 * π * (1 / 4 * lowL κ ν L) * (coordOf r (traceSeq τ p.1.1 0 n) ^ 2 / traceWeight ν)
        ≤ 2 * π * (1 / 4 * lowL κ ν L) * ‖cylMode τ p.1.1 n 0‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hq (by positivity)
      _ = 2 * π * (1 / 4 * (lowL κ ν L * ‖cylMode τ p.1.1 n 0‖ ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hm hπ

end Lower

end ArithCoh.Jorgenson.Gluing.CollarDtN
