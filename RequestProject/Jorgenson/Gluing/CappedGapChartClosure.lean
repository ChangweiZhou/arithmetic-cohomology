module

public import RequestProject.Jorgenson.Gluing.CappedGapChart
public import RequestProject.Jorgenson.Gluing.CappedDensityLocal

/-!
# The cap-side Poincaré inequality on the cap-pair form domain (uniform gap, capped side)

The closure step of `CappedGapChart`. On the convex cap `capProfile' δ` with the NS spin weights
`wq = ρ^{-1/2}`, `wm = ρ · wq` (`ρ = capProfile' δ`):

* `capDq`, `capDm`: the ∂̄- and `L²`-densities of a chart function; `fun_energy_ann`,
  `fun_mass_ann`: over an annulus they are `capCylEnergy`, `capCylMass` of the cap frame `capG`;
* **`fun_poincare`**: every smooth `F : ℂ → ℂ` vanishing on `|z| = r` satisfies
  `(1/64) ∫_{|z|<r} wm |F|² ≤ ∫_{|z|<r} wq |∂̄F|²` (absolute constant, any `δ > 0`, any `r > 0`);
* **`matchedCap_poincare`**: on the matched cap-pair energy space `matchedCapV L hr₁ hr₂` (the
  graph closure of pairs of smooth chart functions on the two cap discs `|z| < rᵢ`, `rᵢ ≤ 1`),
  every element `w` with zero trace on the two gluing circles satisfies
  `(1/64) gM(w, w) ≤ gQ(w, w)`, **uniformly in the cap length `L`**. Proof: the zero-trace
  elements are limits of smooth pairs supported in the open discs (`capLocalDense`), for which
  this is `fun_poincare` on each disc, and the inequality is closed.
-/

@[expose] public noncomputable section

open scoped Real Topology Interval ContDiff InnerProductSpace
open Set MeasureTheory Filter Metric
open ArithCoh.Archimedean ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Gluing ArithCoh.Jorgenson.Gluing.CollarDtN
open ArithCoh.Jorgenson.Gluing.NeckTrace ArithCoh.Jorgenson.Gluing.UniformGap
open ArithCoh.Jorgenson.Gluing.CappedSplit

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.CappedGapChart

/-! ### Open and closed discs -/

theorem ball_ae_eq_closedBall (r : ℝ) : ball (0 : ℂ) r =ᵐ[volume] closedBall (0 : ℂ) r :=
  ball_subset_closedBall.eventuallyLE.antisymm (ae_le_set.2 (by
    rw [closedBall_diff_ball]; exact Measure.addHaar_sphere volume 0 r))

theorem setIntegral_ball_eq (f : ℂ → ℝ) (r : ℝ) :
    ∫ z in ball (0 : ℂ) r, f z = ∫ z, (closedBall (0 : ℂ) r).indicator f z := by
  rw [integral_indicator measurableSet_closedBall]
  exact setIntegral_congr_set (ball_ae_eq_closedBall r)

/-! ### Chart functions on the cap -/

section Fun

/-- The ∂̄-density `ρ^{-1/2} |∂̄F|²` of a chart function on the cap `ρ = capProfile' δ`. -/
def capDq (δ : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℝ :=
  1 / Real.sqrt (capProfile' δ z) * ‖localDbar F z‖ ^ 2

/-- The `L²`-density `ρ · ρ^{-1/2} |F|²`. -/
def capDm (δ : ℝ) (F : ℂ → ℂ) (z : ℂ) : ℝ :=
  capProfile' δ z * (1 / Real.sqrt (capProfile' δ z) * ‖F z‖ ^ 2)

variable {δ : ℝ} (hδ : 0 < δ) {F : ℂ → ℂ} (hF : ContDiff ℝ ∞ F)
include hδ hF

theorem continuous_capWq : Continuous fun z => 1 / Real.sqrt (capProfile' δ z) :=
  continuous_const.div (capProfile'_contDiff hδ).continuous.sqrt fun z =>
    (Real.sqrt_pos.2 (capProfile'_pos hδ z)).ne'

theorem continuous_capDq : Continuous (capDq δ F) :=
  (continuous_capWq hδ hF).mul ((continuous_localDbar hF).norm.pow 2)

theorem continuous_capDm : Continuous (capDm δ F) :=
  (capProfile'_contDiff hδ).continuous.mul ((continuous_capWq hδ hF).mul (hF.continuous.norm.pow 2))

theorem capDq_nonneg (z : ℂ) : 0 ≤ capDq δ F z := by
  unfold capDq; positivity

theorem fun_cylinderC1 (a b : ℝ) :
    CylinderC1 (1 / 2) a b (capG δ F) (capGs δ F) (capGθ δ F) :=
  capFrame_cylinderC1 hδ isOpen_univ (hF.of_le (by exact_mod_cast le_top)).contDiffOn
    fun _ _ _ => mem_univ _

/-- **The annulus ∂̄-energy of a chart function is the cylinder cap energy.** -/
theorem fun_energy_ann {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₁₂ : ρ₁ ≤ ρ₂) :
    ∫ z, (annRegion ρ₁ ρ₂).indicator (capDq δ F) z =
      capCylEnergy δ (Real.log ρ₁) (Real.log ρ₂) (capG δ F) (capGs δ F) (capGθ δ F) := by
  rw [integral_annRegion_cyl _ h₁ h₁₂ (continuous_capDq hδ hF).continuousOn, capCylEnergy,
    intervalIntegral.integral_of_le (Real.log_le_log h₁ h₁₂)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  refine intervalIntegral.integral_congr fun θ _ => ?_
  exact cap_dbar_cyl hδ ((hF.differentiable (by simp)) _)

/-- **The annulus `L²` mass of a chart function is the cylinder cap mass.** -/
theorem fun_mass_ann {ρ₁ ρ₂ : ℝ} (h₁ : 0 < ρ₁) (h₁₂ : ρ₁ ≤ ρ₂) :
    ∫ z, (annRegion ρ₁ ρ₂).indicator (capDm δ F) z =
      capCylMass δ (Real.log ρ₁) (Real.log ρ₂) (capG δ F) := by
  rw [integral_annRegion_cyl _ h₁ h₁₂ (continuous_capDm hδ hF).continuousOn, capCylMass,
    intervalIntegral.integral_of_le (Real.log_le_log h₁ h₁₂)]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
  refine intervalIntegral.integral_congr fun θ _ => ?_
  exact cap_mass_cyl hδ F s θ

/-- **The cap-side Poincaré inequality for a chart function** vanishing on `|z| = r`:
`(1/64) ∫_{|z| ≤ r} ρ^{1/2} |F|² ≤ ∫_{|z| ≤ r} ρ^{-1/2} |∂̄F|²`, for every `δ > 0`. -/
theorem fun_poincare {r : ℝ} (hr0 : 0 < r) (hzero : ∀ z : ℂ, ‖z‖ = r → F z = 0) :
    1 / 64 * ∫ z, (closedBall (0 : ℂ) r).indicator (capDm δ F) z ≤
      ∫ z, (closedBall (0 : ℂ) r).indicator (capDq δ F) z := by
  have hiq : IntegrableOn (capDq δ F) (closedBall (0 : ℂ) r) :=
    (continuous_capDq hδ hF).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have him : IntegrableOn (capDm δ F) (closedBall (0 : ℂ) r) :=
    (continuous_capDm hδ hF).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hb : Real.log r < Real.log r + 1 := by linarith
  have hzG : ∀ θ, capG δ F (Real.log r) θ = 0 := fun θ => by
    rw [capG, cylFrame, hzero _ (by rw [norm_cyl, Real.exp_log hr0]), mul_zero, mul_zero]
  have hE : ∀ s₀ ≤ Real.log r, capCylEnergy δ s₀ (Real.log r) (capG δ F) (capGs δ F)
      (capGθ δ F) ≤ ∫ z, (closedBall (0 : ℂ) r).indicator (capDq δ F) z := by
    intro s₀ hs₀
    have h := fun_energy_ann hδ hF (Real.exp_pos s₀) ((Real.le_log_iff_exp_le hr0).mp hs₀)
    rw [Real.log_exp] at h
    rw [← h]
    exact integral_mono ((hiq.mono_set (annRegion_subset_closedBall _ _)).integrable_indicator
        (measurableSet_annRegion _ _)) (hiq.integrable_indicator measurableSet_closedBall)
      fun z => indicator_le_indicator_of_subset (annRegion_subset_closedBall _ _)
        (capDq_nonneg hδ hF) z
  have hF0 : ContinuousAt F 0 := hF.continuous.continuousAt
  have key : ∀ s₁ ≤ Real.log r, 1 / 64 * capCylMass δ s₁ (Real.log r) (capG δ F) ≤
      ∫ z, (closedBall (0 : ℂ) r).indicator (capDq δ F) z := fun s₁ h1 =>
    capCyl_poincare_tip (fun a => fun_cylinderC1 hδ hF a (Real.log r + 1)) hδ hb hzG
      ⟨_, capG_tip hδ hF0⟩ hE h1
  have hT : Tendsto (fun s₀ => capCylMass δ s₀ (Real.log r) (capG δ F)) atBot
      (𝓝 (∫ z, (closedBall (0 : ℂ) r).indicator (capDm δ F) z)) := by
    refine (tendsto_annRegion_integral him).congr' ?_
    filter_upwards [eventually_le_atBot (Real.log r)] with s₀ hs₀
    have := fun_mass_ann hδ hF (Real.exp_pos s₀) ((Real.le_log_iff_exp_le hr0).mp hs₀)
    rwa [Real.log_exp] at this
  exact le_of_tendsto (hT.const_mul (1 / 64)) (eventually_atBot.2 ⟨Real.log r, key⟩)

end Fun

/-! ### The matched cap pair -/

section Matched

theorem wPair_matchedWq (L r : ℝ) (g : ℂ → ℂ) :
    wPair (matchedWq L) r (localDbar g) (localDbar g) =
      ∫ z, (closedBall (0 : ℂ) r).indicator (capDq (capRadius L) g) z := by
  rw [wPair_self, setIntegral_ball_eq]
  rfl

theorem wPair_matchedWm (L r : ℝ) (g : ℂ → ℂ) :
    wPair (matchedWm L) r g g =
      ∫ z, (closedBall (0 : ℂ) r).indicator (capDm (capRadius L) g) z := by
  rw [wPair_self, setIntegral_ball_eq]
  congr 1
  funext z
  congr 1
  funext z
  simp only [matchedWm, matchedWq, capDm]
  ring

theorem eq_zero_of_tsupport {g : ℂ → ℂ} {r : ℝ} (h : tsupport g ⊆ ball (0 : ℂ) r) {z : ℂ}
    (hz : ‖z‖ = r) : g z = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm => by
    have := h hm
    rw [mem_ball, dist_zero_right] at this
    linarith

/-- **The smooth cap pairs supported in the open discs satisfy the Poincaré inequality.** -/
theorem matchedCap_poincare_supp (L : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (x : capPre) (hx : x ∈ capSupp r₁ r₂) :
    1 / 64 * capMb (matchedWm L) r₁ r₂ x x ≤ capQb (matchedWq L) r₁ r₂ x x := by
  have hδ := capRadius_pos L
  have h1 := fun_poincare hδ (capPre_fst x) hr₁ fun z hz => eq_zero_of_tsupport hx.1 hz
  have h2 := fun_poincare hδ (capPre_snd x) hr₂ fun z hz => eq_zero_of_tsupport hx.2 hz
  rw [capMb, capQb, wPair_matchedWm, wPair_matchedWm, wPair_matchedWq, wPair_matchedWq]
  linarith

/-- An inequality `c · m ≤ q` on a set of local sections passes to the closure of its graph. -/
theorem graph_closure_le {M B : Type*} [AddCommGroup M] [Module ℝ M]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B] [CompleteSpace B]
    (qP mP : CollarDtN.PosForm M) (γ : M →ₗ[ℝ] B) (c : ℝ) (T : Set M)
    (hT : ∀ x ∈ T, c * mP.b x x ≤ qP.b x x) {w : GV qP mP γ}
    (hw : w ∈ closure (gΦV qP mP γ '' T)) : c * gM qP mP γ w w ≤ gQ qP mP γ w w := by
  have hclosed : IsClosed {v : GV qP mP γ | c * gM qP mP γ v v ≤ gQ qP mP γ v v} :=
    isClosed_le (continuous_const.mul ((gM qP mP γ).continuous.clm_apply continuous_id))
      ((gQ qP mP γ).continuous.clm_apply continuous_id)
  refine closure_minimal ?_ hclosed hw
  rintro _ ⟨x, hx, rfl⟩
  show c * gM qP mP γ (gΦV qP mP γ x) (gΦV qP mP γ x) ≤
    gQ qP mP γ (gΦV qP mP γ x) (gΦV qP mP γ x)
  rw [gQ_ΦV, gM_ΦV]
  exact hT x hx

/-- **The cap-side Poincaré inequality on the cap-pair form domain**, uniform in the cap length:
for every `L`, radii `0 < rᵢ ≤ 1` and every element `w` of the matched cap-pair energy space with
zero trace on the two gluing circles, `(1/64) gM(w, w) ≤ gQ(w, w)`. -/
theorem matchedCap_poincare (L : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr₁1 : r₁ ≤ 1)
    (hr₂1 : r₂ ≤ 1) (w : matchedCapV L hr₁ hr₂)
    (hw : gγ (capQ r₁ r₂ (continuous_matchedWq L) (matchedWq_nonneg L))
      (capM r₁ r₂ (continuous_matchedWm L) (matchedWm_nonneg L)) (capγ hr₁ hr₂) w = 0) :
    1 / 64 * gM (capQ r₁ r₂ (continuous_matchedWq L) (matchedWq_nonneg L))
        (capM r₁ r₂ (continuous_matchedWm L) (matchedWm_nonneg L)) (capγ hr₁ hr₂) w w ≤
      gQ (capQ r₁ r₂ (continuous_matchedWq L) (matchedWq_nonneg L))
        (capM r₁ r₂ (continuous_matchedWm L) (matchedWm_nonneg L)) (capγ hr₁ hr₂) w w :=
  graph_closure_le _ _ _ _ (capSupp r₁ r₂) (fun x hx => by
      rw [capQ_b, capM_b]; exact matchedCap_poincare_supp L hr₁ hr₂ x hx)
    (capLocalDense (hcq := continuous_matchedWq L) (hnq := matchedWq_nonneg L)
      (hcm := continuous_matchedWm L) (hnm := matchedWm_nonneg L) hr₁ hr₂ hr₁1 hr₂1 w hw)

end Matched

end ArithCoh.Jorgenson.Gluing.CappedGapChart
