module

public import RequestProject.Jorgenson.Gluing.UniformGapIMSOutsideUpper
public import RequestProject.Jorgenson.Gluing.OutsideHS
public import RequestProject.Jorgenson.Gluing.GluingAssemblyResidual

/-!
# The outside Hilbert–Schmidt sum at the matched radii (residual `FibreUniformOutsideHSMatched`)

At the matched radii `ρ₁ = |τ|/r₀`, `ρ₂ = r₀` (`0 < r₀ < ⅛`) the collars used by the outside
bounds of `OutsideHS` can be chosen with **fixed logarithmic widths**: the inner collar
`[ρ₁/2, ρ₁]` (width `log 2`; `4|τ| < ρ₁/2` since `r₀ < ⅛`) and the outer collar `[r₀, 4r₀/3]`
(width `log (4/3)`). Once `|τ| ≤ r₀²/2`, the test-bump radii are `R₁ = log 2`, `R₂ = log (4/3)`,
and the bump derivatives are bounded independently of the centre (`deriv_testBump_bound`: a
`ContDiffBump` is a translate of the centred one). So every constant of the per-mode gap estimate
is independent of `τ`:

* **`nsOutside_diag_entry_le_matched`**: `⟪(R_out(t) − R_out(s)) b_k, b_k⟫ ≤ C / w_k²`, one `C`
  for all `τ` with `|τ| ≤ r₀²/2`;
* **`nsOutside_diag_sum_le_matched`**: `Σ_k ⟪(R_out(t) − R_out(s)) b_k, b_k⟫ ≤ D`, one `D`;
* **`fibreUniformOutsideHSMatched_of_tendsto`**: the residual `FibreUniformOutsideHSMatched`
  for `τ_m → 0` and `0 < r₀ < ⅛`.
-/

@[expose] public noncomputable section

open scoped InnerProductSpace Real ContDiff Topology ENNReal Manifold
open Set Filter MeasureTheory
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KerForm ArithCoh.Jorgenson.Gluing.Krein
open ArithCoh.Jorgenson.Gluing.HilbertSchmidt ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry ArithCoh.Jorgenson.Degeneration.Conformal

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.FibreMatched

/-! ### The test bump is a translate -/

theorem testBump_congr {x₀ R R' : ℝ} (h : R = R') (hR : 0 < R) (hR' : 0 < R') :
    testBump x₀ R hR = testBump x₀ R' hR' := by
  subst h; rfl

theorem testBump_apply_shift (x₀ R : ℝ) (hR : 0 < R) (x : ℝ) :
    testBump x₀ R hR x = testBump 0 R hR (x - x₀) := by
  show (someContDiffBumpBase ℝ).toFun _ _ = (someContDiffBumpBase ℝ).toFun _ _
  simp [testBump]

/-- **The bump derivatives are bounded independently of the centre.** -/
theorem deriv_testBump_bound {R : ℝ} (hR : 0 < R) :
    ∃ M : ℝ, ∀ x₀ x : ℝ, ‖deriv (testBump x₀ R hR) x‖ ≤ M := by
  have hc : Continuous (deriv (testBump 0 R hR)) :=
    (contDiff_testBump hR).continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support (testBump 0 R hR).hasCompactSupport.deriv
  refine ⟨M, fun x₀ x => ?_⟩
  have e : (testBump x₀ R hR : ℝ → ℝ) = fun y => testBump 0 R hR (y - x₀) :=
    funext (testBump_apply_shift x₀ R hR)
  rw [e, deriv_comp_sub_const]
  exact hM _

/-! ### The matched fibre -/

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
variable (B : BaseCharts X) (S : FiniteHolAtlas X) (P : SpinAtlas S)
variable (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
variable (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
variable (A : AtlasMetric (baseMetricChart (X := X)))

set_option maxHeartbeats 4000000 in
/-- **Diagonal entries of `R_out(t) − R_out(s)` at the matched radii are `O(w⁻²)`, uniformly in
`τ`** (`|τ| ≤ r₀²/2`). -/
theorem nsOutside_diag_entry_le_matched {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ < 1 / 8)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ C : ℝ, ∀ (τ : Parameter)
      (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
      (h₁ : 4 * ‖τ.value‖ < ‖τ.value‖ / r₀) (h₁₂ : ‖τ.value‖ / r₀ < r₀) (h₂ : r₀ < 1 / 4),
      ‖τ.value‖ ≤ r₀ ^ 2 / 2 → ∀ k : TwoIdx,
      ⟪((nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R t -
          (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R s) (twoVec k), twoVec k⟫_ℝ ≤
        C / traceWeight ((k.2.1 : ℝ) + 1 / 2) ^ 2 := by
  have ht := hs.trans hst
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl43 : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  obtain ⟨M₁, hM₁⟩ := deriv_testBump_bound hl2
  obtain ⟨M₂, hM₂⟩ := deriv_testBump_bound hl43
  set K₁ := 4 * (t - s) + 2 * Real.log 2 * M₁ ^ 2 / Real.log 2 + 3 / (s * Real.log 2 ^ 4)
    with hK₁d
  set K₂ := 4 * (t - s) + 2 * Real.log (4 / 3) * M₂ ^ 2 / Real.log (4 / 3) +
    3 / (s * Real.log (4 / 3) ^ 4) with hK₂d
  have hts : 0 ≤ t - s := by linarith
  have hK₁ : 0 ≤ K₁ := by rw [hK₁d]; positivity
  have hK₂ : 0 ≤ K₂ := by rw [hK₂d]; positivity
  have hc0 : 0 < Real.sqrt (min 1 (4 * s)) := Real.sqrt_pos.2 (lt_min one_pos (by linarith))
  refine ⟨π / 2 * (K₁ + K₂) / Real.sqrt (min 1 (4 * s)), ?_⟩
  intro τ Pt h₁ h₁₂ h₂ hτ k
  have hτ0 : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  set ρ₁ := ‖τ.value‖ / r₀ with hρ₁d
  have hρ₁ : 0 < ρ₁ := div_pos hτ0 hr₀
  -- the collars
  have k₁ : 4 * ‖τ.value‖ < ρ₁ / 2 := by
    rw [hρ₁d, div_div, lt_div_iff₀ (by positivity)]; nlinarith
  have k₁₁ : ρ₁ / 2 < ρ₁ := half_lt_self hρ₁
  have k₂₂ : r₀ < 4 * r₀ / 3 := by linarith
  have k₂ : 4 * r₀ / 3 < 1 / 4 := by linarith
  have hρ₁small : ρ₁ ≤ r₀ / 2 := by
    rw [hρ₁d, div_le_iff₀ hr₀]; nlinarith
  have eℓ₁ : Real.log (ρ₁ / (ρ₁ / 2)) = Real.log 2 := by
    congr 1; field_simp
  have eℓ₂ : Real.log (4 * r₀ / 3 / r₀) = Real.log (4 / 3) := by
    congr 1; field_simp
  have eR₁ : min (Real.log (ρ₁ / (ρ₁ / 2))) (Real.log (r₀ / ρ₁)) = Real.log 2 := by
    rw [eℓ₁]
    refine min_eq_left (Real.log_le_log (by norm_num) ?_)
    rw [le_div_iff₀ hρ₁]; linarith
  have eR₂ : min (Real.log (r₀ / ((ρ₁ + r₀) / 2))) (Real.log (4 * r₀ / 3 / r₀)) =
      Real.log (4 / 3) := by
    rw [eℓ₂]
    refine min_eq_right (Real.log_le_log (by norm_num) ?_)
    rw [le_div_iff₀ (by positivity)]; linarith
  have hR₁ : 0 < min (Real.log (ρ₁ / (ρ₁ / 2))) (Real.log (r₀ / ρ₁)) := by rw [eR₁]; exact hl2
  have hR₂ : 0 < min (Real.log (r₀ / ((ρ₁ + r₀) / 2))) (Real.log (4 * r₀ / 3 / r₀)) := by
    rw [eR₂]; exact hl43
  have hU₁ := nsOutside_R_upper_fst_of_bound B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₁ k₁₁
    _ rfl hR₁ M₁ (fun x _ => by rw [testBump_congr eR₁ hR₁ hl2]; exact hM₁ _ x)
  have hU₂ := nsOutside_R_upper_snd_of_bound B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₂₂ k₂
    _ rfl hR₂ M₂ (fun x _ => by rw [testBump_congr eR₂ hR₂ hl43]; exact hM₂ _ x)
  rw [eR₁, eℓ₁] at hU₁
  rw [eR₂, eℓ₂] at hU₂
  obtain ⟨i, n, r⟩ := k
  rw [ContinuousLinearMap.sub_apply, inner_sub_left]
  have hw := traceWeight_pos ((n : ℝ) + 1 / 2)
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · have hlow := lowR_ge (collarKappa_sq ((n : ℝ) + 1 / 2) hs.le) hs
      (abs_lt_collarKappa _ hs) hl2
    have hg := gap_le ((n : ℝ) + 1 / 2) (M := M₁) hs hst.le hl2 hl2
      (low := lowR (collarKappa ((n : ℝ) + 1 / 2) s) ((n : ℝ) + 1 / 2) (Real.log 2) +
        ((n : ℝ) + 1 / 2)) (by linarith)
    rw [← hK₁d] at hg
    have hL := nsOutside_R_lower_fst B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₁ k₁₁ k₂₂ k₂
      hs n r
    rw [eℓ₁] at hL
    exact entry_le_of_bounds hw hc0 hK₁ (by linarith) (hU₁ t ht n r) hL (by linarith)
  · have hlow := lowL_ge (collarKappa_sq ((n : ℝ) + 1 / 2) hs.le) hs
      (abs_lt_collarKappa _ hs) hl43
    have hg := gap_le ((n : ℝ) + 1 / 2) (M := M₂) hs hst.le hl43 hl43
      (low := lowL (collarKappa ((n : ℝ) + 1 / 2) s) ((n : ℝ) + 1 / 2) (Real.log (4 / 3)) -
        ((n : ℝ) + 1 / 2)) (by linarith)
    rw [← hK₂d] at hg
    have hL := nsOutside_R_lower_snd B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂ k₁ k₁₁ k₂₂ k₂
      hs n r
    rw [eℓ₂] at hL
    exact entry_le_of_bounds hw hc0 hK₂ (by linarith) (hU₂ t ht n r) hL (by linarith)

/-- **The outside diagonal sum at the matched radii is bounded uniformly in `τ`.** -/
theorem nsOutside_diag_sum_le_matched {r₀ : ℝ} (hr₀ : 0 < r₀) (hr₀' : r₀ < 1 / 8)
    {s t : ℝ} (hs : 0 < s) (hst : s < t) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (τ : Parameter)
      (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
      (h₁ : 4 * ‖τ.value‖ < ‖τ.value‖ / r₀) (h₁₂ : ‖τ.value‖ / r₀ < r₀) (h₂ : r₀ < 1 / 4),
      ‖τ.value‖ ≤ r₀ ^ 2 / 2 →
      ∑' k, ENNReal.ofReal
        ⟪((nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R t -
            (nsOutside B τ S P e₁ e₂ he₁ he₂ hcharts A Pt h₁ h₁₂ h₂).R s) (twoCircleBasis k),
          twoCircleBasis k⟫_ℝ ≤ ENNReal.ofReal D := by
  obtain ⟨C, hC⟩ := nsOutside_diag_entry_le_matched B S P e₁ e₂ he₁ he₂ hcharts A hr₀ hr₀' hs hst
  set T := ∑' k : TwoIdx, ENNReal.ofReal (C / traceWeight ((k.2.1 : ℝ) + 1 / 2) ^ 2) with hTd
  have hT : T ≠ ⊤ := by
    rw [hTd, tsum_twoIdx (fun n => ENNReal.ofReal (C / traceWeight ((n : ℝ) + 1 / 2) ^ 2))]
    exact ENNReal.mul_ne_top (by simp) (tsum_annulus_bound_ne_top (by norm_num) (by norm_num) C)
  refine ⟨T.toReal, ENNReal.toReal_nonneg, fun τ Pt h₁ h₁₂ h₂ hτ => ?_⟩
  rw [ENNReal.ofReal_toReal hT]
  exact ENNReal.tsum_le_tsum fun k => by
    rw [twoCircleBasis_apply]; exact ENNReal.ofReal_le_ofReal (hC τ Pt h₁ h₁₂ h₂ hτ k)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1000000 in
/-- **The residual `FibreUniformOutsideHSMatched`** for `τ_m → 0` and `0 < r₀ < ⅛`. -/
theorem fibreUniformOutsideHSMatched_of_tendsto (τ : ℕ → Parameter)
    (hτ : Tendsto (fun m => (τ m).value) atTop (𝓝 0)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀' : r₀ < 1 / 8) :
    GluingAssembly.FibreUniformOutsideHSMatched B S hcharts A P e₁ e₂ he₁ he₂ τ r₀ := by
  obtain ⟨D, hD, H⟩ := nsOutside_diag_sum_le_matched B S P e₁ e₂ he₁ he₂ hcharts A hr₀ hr₀'
    (s := 1 / 2) (t := 1) (by norm_num) (by norm_num)
  refine ⟨D, hD, ?_⟩
  have hn := hτ.norm
  rw [norm_zero] at hn
  filter_upwards [hn.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < r₀ ^ 2 / 2))] with m hm
  intro h₁ h₁₂ h₂
  exact H (τ m) (plumbingSpinAnalyticPartition B (τ m) S P e₁ e₂ he₁ he₂ hcharts) h₁ h₁₂ h₂ hm

end ArithCoh.Jorgenson.Gluing.FibreMatched
