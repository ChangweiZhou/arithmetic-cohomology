module

public import RequestProject.Theta.SpinRefine.SpinAtlasOfSqrt

/-!
# The gauged spin line has the same `h⁰` and the same spin quadratic form

For `Q : SpinSqrt c` (spin witness `h` of `c`, chartwise square roots `s`), on the same atlas:

* `SpinSqrt.gaugeSectionsEquiv`: `t ↦ s · t` is a linear isomorphism
  `c.sections ≃ₗ Q.gauge.sections`; hence `SpinSqrt.gauge_h0 : Q.gauge.h0 = c.h0`;
* `SpinSqrt.spinLiftPeriodic_gauge_iff`, `SpinSqrt.spinQuadraticOf_gauge`: for every immersed
  loop `γ`, the square-root lift of `h` along `γ` on `c` is periodic iff the one of `1` on
  `Q.gauge` is (`u ↦ s · u`), so the spin quadratic values agree.
-/

@[expose] public noncomputable section

open Set Topology
open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
open ArithCoh.Jorgenson.Degeneration.Plumbing

namespace ArithCoh.Theta.SpinRefine.SpinSqrt

variable {M : Type} [TopologicalSpace M] {S : FiniteHolAtlas M} {c : LineCocycle S}
  (Q : SpinSqrt c)

/-- Multiplication by `s`, chartwise. -/
def mulS : (S.ι → ℂ → ℂ) →ₗ[ℂ] (S.ι → ℂ → ℂ) where
  toFun t i z := Q.s i z * t i z
  map_add' t u := by ext i z; simp [mul_add]
  map_smul' a t := by ext i z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Division by `s`, chartwise. -/
def divS : (S.ι → ℂ → ℂ) →ₗ[ℂ] (S.ι → ℂ → ℂ) where
  toFun t i z := t i z / Q.s i z
  map_add' t u := by ext i z; simp [add_div]
  map_smul' a t := by ext i z; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem mulS_mem {t : S.ι → ℂ → ℂ} (ht : t ∈ c.sections) : Q.mulS t ∈ Q.gauge.sections := by
  refine ⟨fun i => (Q.s_diff i).mul (ht.1 i), fun i z hz => ?_, fun i j z hz => ?_⟩
  · change Q.s i z * t i z = 0; rw [ht.2.1 i z hz, mul_zero]
  · change Q.s i z * t i z = c.coeff i j z * Q.s i z / Q.s j (transition S.chart i j z) *
      (Q.s j (transition S.chart i j z) * t j (transition S.chart i j z))
    have hs := Q.s_ne (transition_mem_target hz)
    rw [ht.2.2 i j z hz]
    field_simp

theorem divS_mem {t : S.ι → ℂ → ℂ} (ht : t ∈ Q.gauge.sections) : Q.divS t ∈ c.sections := by
  refine ⟨fun i => (ht.1 i).div (Q.s_diff i) fun z hz => Q.s_ne hz, fun i z hz => ?_,
    fun i j z hz => ?_⟩
  · change t i z / Q.s i z = 0; rw [ht.2.1 i z hz, zero_div]
  · change t i z / Q.s i z = c.coeff i j z * (t j (transition S.chart i j z) /
      Q.s j (transition S.chart i j z))
    have hs := Q.s_ne (transition_mem_target hz)
    have hsi := Q.s_ne hz.1
    rw [ht.2.2 i j z hz]
    change c.coeff i j z * Q.s i z / Q.s j (transition S.chart i j z) *
      t j (transition S.chart i j z) / Q.s i z = _
    field_simp

/-- **The gauge isomorphism of section spaces.** -/
def gaugeSectionsEquiv : c.sections ≃ₗ[ℂ] Q.gauge.sections :=
  LinearEquiv.ofLinear (Q.mulS.restrict fun _ ht => Q.mulS_mem ht)
    (Q.divS.restrict fun _ ht => Q.divS_mem ht)
    (LinearMap.ext fun t => Subtype.ext (funext fun i => funext fun z => by
      change Q.s i z * (t.1 i z / Q.s i z) = t.1 i z
      by_cases hz : z ∈ (S.chart i).target
      · exact mul_div_cancel₀ _ (Q.s_ne hz)
      · rw [t.2.2.1 i z hz, zero_div, mul_zero]))
    (LinearMap.ext fun t => Subtype.ext (funext fun i => funext fun z => by
      change Q.s i z * t.1 i z / Q.s i z = t.1 i z
      by_cases hz : z ∈ (S.chart i).target
      · exact mul_div_cancel_left₀ _ (Q.s_ne hz)
      · rw [t.2.2.1 i z hz, mul_zero, zero_div]))

/-- **`h⁰` is unchanged by the gauge.** -/
theorem gauge_h0 : Q.gauge.h0 = c.h0 :=
  (LinearEquiv.finrank_eq Q.gaugeSectionsEquiv).symm

/-! ### The spin quadratic form -/

theorem curve_mem (γ : ImmersedLoop S) (k : Fin (γ.len + 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ.chain.curve k t ∈ (S.chart (γ.chain.index k)).target :=
  γ.chain.mem k (by rwa [uIcc_of_le zero_le_one])

theorem continuousOn_s_curve (γ : ImmersedLoop S) (k : Fin (γ.len + 1)) :
    ContinuousOn (fun t => Q.s (γ.chain.index k) (γ.chain.curve k t)) (Icc (0 : ℝ) 1) :=
  (Q.s_diff _).continuousOn.comp (γ.chain.smooth k).continuous.continuousOn
    fun _ ht => curve_mem γ k ht

/-- At a join `zᵢ → zⱼ` of chart points of the same point, `Tᵢⱼ zᵢ = zⱼ`. -/
theorem transition_join {i j : S.ι} {z w : ℂ}
    (hw : w ∈ (S.chart j).target) (hzw : (S.chart i).symm z = (S.chart j).symm w) :
    transition S.chart i j z = w := by
  change S.chart j ((S.chart i).symm z) = w; rw [hzw, (S.chart j).right_inv hw]

theorem spinLiftPeriodic_gauge_iff (γ : ImmersedLoop S) :
    SpinLiftPeriodic S c Q.h γ ↔ SpinLiftPeriodic S Q.gauge (fun _ _ => 1) γ := by
  set σ : Fin (γ.len + 1) → ℝ → ℂ := fun k t => Q.s (γ.chain.index k) (γ.chain.curve k t)
  have hσ : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, σ k t ≠ 0 := fun k t ht => Q.s_ne (curve_mem γ k ht)
  have hσsq : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, σ k t ^ 2 = Q.h (γ.chain.index k) (γ.chain.curve k t) :=
    fun k t ht => Q.s_sq _ _ (curve_mem γ k ht)
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hjoin : ∀ k l : Fin (γ.len + 1),
      (S.chart (γ.chain.index k)).symm (γ.chain.curve k 1) =
        (S.chart (γ.chain.index l)).symm (γ.chain.curve l 0) →
      Q.gauge.coeff (γ.chain.index k) (γ.chain.index l) (γ.chain.curve k 1) =
        c.coeff (γ.chain.index k) (γ.chain.index l) (γ.chain.curve k 1) * σ k 1 / σ l 0 :=
    fun k l he => by
      change _ * _ / Q.s _ (transition S.chart _ _ _) = _
      rw [transition_join (curve_mem γ l h0) he]
  have hseam := γ.closed
  unfold ArithCoh.Jorgenson.Degeneration.Differentials.ChartChain.finish
    ArithCoh.Jorgenson.Degeneration.Differentials.ChartChain.start at hseam
  constructor
  · rintro ⟨u, hc, hp, hj, hs⟩
    refine ⟨fun k t => σ k t * u k t, fun k => (Q.continuousOn_s_curve γ k).mul (hc k),
      fun k t ht => ?_, fun k => ?_, ?_⟩
    · have := hp k t ht; rw [← hσsq k t ht] at this; simpa [mul_pow, mul_assoc] using this
    · beta_reduce; rw [hjoin _ _ (γ.chain.join k), hj k]; field_simp [hσ k.succ 0 h0]
    · beta_reduce; rw [hjoin _ _ hseam, hs]; field_simp [hσ 0 0 h0]
  · rintro ⟨u, hc, hp, hj, hs⟩
    refine ⟨fun k t => u k t / σ k t, fun k => (hc k).div (Q.continuousOn_s_curve γ k) (hσ k),
      fun k t ht => ?_, fun k => ?_, ?_⟩
    · have := hp k t ht; rw [← hσsq k t ht]; field_simp [hσ k t ht]; simpa using this
    · have := hj k; rw [hjoin _ _ (γ.chain.join k)] at this
      change u _ 1 / σ _ 1 = _ * (u _ 0 / σ _ 0); rw [this]
      field_simp [hσ k.castSucc 1 h1, hσ k.succ 0 h0]
    · rw [hjoin _ _ hseam] at hs
      change u _ 1 / σ _ 1 = _ * (u 0 0 / σ 0 0); rw [hs]
      field_simp [hσ (Fin.last γ.len) 1 h1, hσ 0 0 h0]

/-- **The spin quadratic value is unchanged by the gauge** (witness `h` on `c` versus `1` on the
gauged cocycle, the witness the `SpinAtlas` line carries). -/
theorem spinQuadraticOf_gauge (γ : ImmersedLoop S) :
    spinQuadraticOf S c Q.h γ = spinQuadraticOf S Q.gauge (fun _ _ => 1) γ := by
  unfold spinQuadraticOf
  by_cases hp : SpinLiftPeriodic S c Q.h γ
  · rw [if_pos hp, if_pos ((Q.spinLiftPeriodic_gauge_iff γ).mp hp)]
  · rw [if_neg hp, if_neg (mt (Q.spinLiftPeriodic_gauge_iff γ).mpr hp)]

end ArithCoh.Theta.SpinRefine.SpinSqrt
