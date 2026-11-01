module

public import RequestProject.Jorgenson.Degeneration.KernelSewingSeed

/-!
# Continuity of the sewing in the pole

For a family of seeds `f₀ w` (`w` in a compact pole set `P`) whose regular parts at the `B`-charts
are jointly continuous on `(unit circle) × P`, the seed coefficients and hence the solved sewing
coefficients depend continuously on `w` (`seedVec_continuousOn`, `famCoeffs_continuousOn`): the
seed coefficients are Cauchy coefficients on the unit circle (bounded by the sup norm there), and
the Neumann solution is a continuous linear map. The angular weights are Lipschitz in the
coefficients, the weighted integral is jointly continuous, and the coefficient functions are
jointly continuous in `(a, z)` on `CoeffSpace × (unit disk)`. Hence the exterior correction and
the neck coefficient of the sewn seeds are jointly continuous in `(z, w)`
(`famCorrection_continuousOn`, `famNeck_continuousOn`).
-/

@[expose] public noncomputable section

open Set Topology TopologicalSpace Filter
open scoped BoundedContinuousFunction

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.KernelSewing

open ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.Differentials ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Degeneration.Fay

/-! ### Elementary continuity facts -/

theorem weightedIntegral_add_left (m m' f : AngularFunctions) :
    weightedIntegralCLM (m + m') f = weightedIntegralCLM m f + weightedIntegralCLM m' f := by
  rw [weightedIntegral_comm, map_add, weightedIntegral_comm f m, weightedIntegral_comm f m']

theorem weightedIntegral_smul_left (c : ℂ) (m f : AngularFunctions) :
    weightedIntegralCLM (c • m) f = c • weightedIntegralCLM m f := by
  rw [weightedIntegral_comm, map_smul, weightedIntegral_comm f m]

/-- The weighted integral as a continuous bilinear map. -/
def weightedIntegralBilinear : AngularFunctions →L[ℂ] AngularFunctions →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun m f => weightedIntegralCLM m f)
      (fun m m' f => weightedIntegral_add_left m m' f)
      (fun c m f => weightedIntegral_smul_left c m f)
      (fun m f f' => map_add _ f f')
      (fun c m f => map_smul _ c f))
    (2 * Real.pi) (fun m f => by
      have h := weightedIntegral_bound m f
      simpa only [LinearMap.mk₂_apply, mul_assoc] using h)

theorem weightedIntegral_continuous :
    Continuous (fun p : AngularFunctions × AngularFunctions => weightedIntegralCLM p.1 p.2) :=
  weightedIntegralBilinear.continuous₂

section Weights

variable (j : Fin 2) (τ : ℂ) {ρ : ℝ} (hρ : 0 < ρ) (hτ : ‖τ‖ < ρ)

theorem angularWeight_sub_norm (a b : CoeffSpace) :
    ‖angularWeight a j τ hρ hτ - angularWeight b j τ hρ hτ‖ ≤
      ((2 * Real.pi)⁻¹ * (‖τ‖ / ρ) * (1 - ‖τ‖ / ρ)⁻¹) * ‖a - b‖ := by
  have hr : 0 < 1 - ‖τ‖ / ρ := sub_pos.mpr ((div_lt_one hρ).mpr hτ)
  apply (BoundedContinuousFunction.norm_le (by positivity)).mpr
  intro t
  have hz := reflectedCircle_mem τ hρ hτ t
  have hz' : ‖τ / circleMap 0 ρ t‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have heq : (angularWeight a j τ hρ hτ - angularWeight b j τ hρ hτ) t =
      angularWeightValue (a - b) j τ ρ t := by
    change angularWeightValue a j τ ρ t - angularWeightValue b j τ ρ t = _
    unfold angularWeightValue
    rw [coefficientFunction_sub a b j hz']
    ring
  rw [heq]
  have h := angularWeightValue_bound (a - b) j τ hρ hτ t
  calc _ ≤ _ := h
    _ = _ := by rw [div_eq_mul_inv]; ring

theorem angularWeight_continuous : Continuous (fun a : CoeffSpace => angularWeight a j τ hρ hτ) := by
  have hr : 0 < 1 - ‖τ‖ / ρ := sub_pos.mpr ((div_lt_one hρ).mpr hτ)
  set C : ℝ := (2 * Real.pi)⁻¹ * (‖τ‖ / ρ) * (1 - ‖τ‖ / ρ)⁻¹ with hC
  have hC0 : 0 ≤ C := by positivity
  apply LipschitzWith.continuous (K := ⟨C, hC0⟩)
  apply LipschitzWith.of_dist_le_mul
  intro a b
  rw [dist_eq_norm, dist_eq_norm]
  exact angularWeight_sub_norm j τ hρ hτ a b

end Weights

theorem coefficientFunction_continuousAt (j : Fin 2) (a₀ : CoeffSpace) {z₀ : ℂ}
    (hz₀ : ‖z₀‖ < 1) :
    ContinuousAt (fun p : CoeffSpace × ℂ => coefficientFunction p.1 j p.2) (a₀, z₀) := by
  have hball : ∀ᶠ p : CoeffSpace × ℂ in 𝓝 (a₀, z₀), ‖p.2‖ < 1 :=
    (continuous_snd.norm.continuousAt).eventually (gt_mem_nhds hz₀)
  have hsplit : (fun p : CoeffSpace × ℂ => coefficientFunction p.1 j p.2) =ᶠ[𝓝 (a₀, z₀)]
      fun p => coefficientFunction (p.1 - a₀) j p.2 + coefficientFunction a₀ j p.2 := by
    filter_upwards [hball] with p hp
    rw [coefficientFunction_sub _ _ j hp]
    ring
  have hzc : ContinuousAt (coefficientFunction a₀ j) z₀ :=
    ((coefficientFunction_holomorphic a₀ j).differentiableAt
      (Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hz₀))).continuousAt
  have h2 : Tendsto (fun p : CoeffSpace × ℂ => coefficientFunction a₀ j p.2) (𝓝 (a₀, z₀))
      (𝓝 (coefficientFunction a₀ j z₀)) :=
    hzc.tendsto.comp continuous_snd.continuousAt
  have h1 : Tendsto (fun p : CoeffSpace × ℂ => coefficientFunction (p.1 - a₀) j p.2) (𝓝 (a₀, z₀))
      (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hb : Tendsto (fun p : CoeffSpace × ℂ => ‖p.1 - a₀‖ / (1 - ‖p.2‖)) (𝓝 (a₀, z₀))
        (𝓝 (‖a₀ - a₀‖ / (1 - ‖z₀‖))) := by
      apply Tendsto.div
      · exact ((continuous_fst.sub continuous_const).norm).continuousAt
      · exact (continuous_const.sub continuous_snd.norm).continuousAt
      · linarith
    rw [sub_self, norm_zero, zero_div] at hb
    apply squeeze_zero' (Eventually.of_forall fun p => norm_nonneg _) _ hb
    filter_upwards [hball] with p hp
    exact coefficientFunction_norm _ j hp
  have h := h1.add h2
  rw [zero_add] at h
  show Tendsto _ _ (𝓝 (coefficientFunction a₀ j z₀))
  exact h.congr' hsplit.symm

theorem solvedCoefficients_continuous (K : KernelColumns) (τ : ℂ) :
    Continuous (fun a₀ : CoeffSpace => K.solvedCoefficients a₀ τ) := by
  classical
  by_cases ha : K.admissible τ
  · simp only [KernelColumns.solvedCoefficients, dif_pos ha, KernelColumns.solution]
    exact ContinuousLinearMap.continuous _
  · simp only [KernelColumns.solvedCoefficients, dif_neg ha]
    exact continuous_id

/-! ### Seed coefficients of a family of seeds -/

section Family

variable (P : Set ℂ) (f : ℂ → Fin 2 → ℂ → ℂ)
  (hf : ∀ w ∈ P, ∀ i, DifferentiableOn ℂ (f w i) (Metric.closedBall 0 1))

/-- The seed coefficient vector of the family (zero off the pole set). -/
def seedVec (w : ℂ) : CoeffSpace := by
  classical
  exact if hw : w ∈ P then fixedSeedCoefficients (f w) (hf w hw) else 0

theorem seedVec_of_mem {w : ℂ} (hw : w ∈ P) :
    seedVec P f hf w = fixedSeedCoefficients (f w) (hf w hw) := by
  classical
  simp only [seedVec, dif_pos hw]

theorem circleCoefficient_sub (g h : ℂ → ℂ) (hg : DifferentiableOn ℂ g (Metric.closedBall 0 1))
    (hh : DifferentiableOn ℂ h (Metric.closedBall 0 1)) (n : ℕ) :
    circleCoefficient g 1 n - circleCoefficient h 1 n =
      circleCoefficient (fun z => g z - h z) 1 n := by
  have := circleCoefficient_add (fun z => g z - h z) h 1 (by norm_num) (hg.sub hh) hh n
  simp only [sub_add_cancel] at this
  rw [this]
  ring

theorem seedVec_continuousOn (hP : IsCompact P)
    (hjoint : ∀ i, ContinuousOn (fun p : ℂ × ℂ => f p.2 i p.1) (Metric.sphere 0 1 ×ˢ P)) :
    ContinuousOn (seedVec P f hf) P := by
  rw [Metric.continuousOn_iff]
  intro b hb ε hε
  have hu (i : Fin 2) := ((isCompact_sphere (0 : ℂ) 1).prod hP).uniformContinuousOn_of_continuous
    (hjoint i)
  have hd (i : Fin 2) := (Metric.uniformContinuousOn_iff.mp (hu i)) (ε / 2) (half_pos hε)
  choose δ hδ hδε using hd
  refine ⟨min (δ 0) (δ 1), lt_min (hδ 0) (hδ 1), ?_⟩
  intro a ha hab
  rw [dist_eq_norm, seedVec_of_mem P f hf ha, seedVec_of_mem P f hf hb]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply (BoundedContinuousFunction.norm_le (half_pos hε).le).mpr
  rintro ⟨i, n⟩
  change ‖circleCoefficient (f a i) 1 n - circleCoefficient (f b i) 1 n‖ ≤ ε / 2
  rw [circleCoefficient_sub _ _ (hf a ha i) (hf b hb i)]
  have hδi : dist a b < δ i := by
    fin_cases i
    · exact lt_of_lt_of_le hab (min_le_left _ _)
    · exact lt_of_lt_of_le hab (min_le_right _ _)
  have hM : ∀ z ∈ Metric.sphere (0 : ℂ) 1, ‖f a i z - f b i z‖ ≤ ε / 2 := by
    intro z hz
    have h := hδε i (z, a) ⟨hz, ha⟩ (z, b) ⟨hz, hb⟩ (by
      rw [Prod.dist_eq, dist_self]
      exact max_lt (hδ i) hδi)
    rw [dist_eq_norm] at h
    exact h.le
  have := circleCoefficient_norm (fun z => f a i z - f b i z) (by norm_num : (0 : ℝ) < 1) hM n
  simpa only [one_pow, div_one] using this

/-- The solved sewing coefficients of the family. -/
def famCoeffs {X : Type*} [TopologicalSpace X] [T2Space X] {B : BaseCharts X}
    {S : FiniteHolAtlas X} {e₁ e₂ : S.ι} (D : FixedKernelData B S e₁ e₂) (τ : ℂ) (w : ℂ) :
    CoeffSpace :=
  D.columns.solvedCoefficients (seedVec P f hf w) τ

theorem famCoeffs_of_mem {X : Type*} [TopologicalSpace X] [T2Space X] {B : BaseCharts X}
    {S : FiniteHolAtlas X} {e₁ e₂ : S.ι} (D : FixedKernelData B S e₁ e₂) (τ : ℂ) {w : ℂ}
    (hw : w ∈ P) : famCoeffs P f hf D τ w = sewnCoeffs D (f w) (hf w hw) τ := by
  rw [famCoeffs, seedVec_of_mem P f hf hw]
  rfl

theorem famCoeffs_continuousOn {X : Type*} [TopologicalSpace X] [T2Space X] {B : BaseCharts X}
    {S : FiniteHolAtlas X} {e₁ e₂ : S.ι} (D : FixedKernelData B S e₁ e₂) (τ : ℂ)
    (hP : IsCompact P)
    (hjoint : ∀ i, ContinuousOn (fun p : ℂ × ℂ => f p.2 i p.1) (Metric.sphere 0 1 ×ˢ P)) :
    ContinuousOn (famCoeffs P f hf D τ) P :=
  (solvedCoefficients_continuous D.columns τ).comp_continuousOn
    (seedVec_continuousOn P f hf hP hjoint)

end Family

/-! ### Joint continuity of the correction and of the neck coefficient -/

section Joint

variable {X : Type*} [TopologicalSpace X] [T2Space X] {B : BaseCharts X}
  {S : FiniteHolAtlas X} {e₁ e₂ : S.ι}

theorem correction_continuousOn (D : FixedKernelData B S e₁ e₂) (τ : ℂ) (hτ : ‖τ‖ < D.radius)
    (P : Set ℂ) (A : ℂ → CoeffSpace) (hA : ContinuousOn A P) (k : S.ι) :
    ContinuousOn (fun p : ℂ × ℂ => correction D (A p.2) τ hτ k p.1)
      (((openAtlas S B.exterior B.exterior_nonempty).chart k).target ×ˢ P) := by
  have hpiece (l : Fin 2) : ContinuousOn (fun p : ℂ × ℂ =>
      weightedIntegralCLM (angularWeight (A p.2) l τ D.radius_pos hτ)
        (coefficient (D.kernel l) k p.1))
      (((openAtlas S B.exterior B.exterior_nonempty).chart k).target ×ˢ P) := by
    have hw : ContinuousOn (fun p : ℂ × ℂ => angularWeight (A p.2) l τ D.radius_pos hτ)
        (((openAtlas S B.exterior B.exterior_nonempty).chart k).target ×ˢ P) :=
      (angularWeight_continuous l τ D.radius_pos hτ).comp_continuousOn
        (hA.comp continuous_snd.continuousOn (fun p hp => hp.2))
    have hk0 : ContinuousOn (coefficient (D.kernel l) k)
        ((openAtlas S B.exterior B.exterior_nonempty).chart k).target :=
      (coefficient_holomorphic (D.kernel l) k).continuousOn
    have hk : ContinuousOn (fun p : ℂ × ℂ => coefficient (D.kernel l) k p.1)
        (((openAtlas S B.exterior B.exterior_nonempty).chart k).target ×ˢ P) :=
      ContinuousOn.comp (g := coefficient (D.kernel l) k) (f := Prod.fst) hk0
        continuousOn_fst (fun p hp => hp.1)
    exact ContinuousOn.comp
      (g := fun q : AngularFunctions × AngularFunctions => weightedIntegralCLM q.1 q.2)
      (f := fun p : ℂ × ℂ => (angularWeight (A p.2) l τ D.radius_pos hτ,
        coefficient (D.kernel l) k p.1))
      weightedIntegral_continuous.continuousOn (hw.prodMk hk) (mapsTo_univ _ _)
  exact (hpiece 0).add (hpiece 1)

theorem neck_continuousOn (τ : Parameter) (r : ℂ) (P : Set ℂ) (A : ℂ → CoeffSpace)
    (hA : ContinuousOn A P) :
    ContinuousOn (fun p : ℂ × ℂ => sewnDifferential τ r (coefficientFunction (A p.2) 0)
      (coefficientFunction (A p.2) 1) p.1) ((τ.neck : Set ℂ) ×ˢ P) := by
  have hn : ∀ p ∈ (τ.neck : Set ℂ) ×ˢ P, p.1 ≠ 0 := fun p hp =>
    norm_pos_iff.mp ((norm_nonneg τ.value).trans_lt hp.1.1)
  have hcf (j : Fin 2) (g : ℂ × ℂ → ℂ) (hg : ContinuousOn g ((τ.neck : Set ℂ) ×ˢ P))
      (hg1 : ∀ p ∈ (τ.neck : Set ℂ) ×ˢ P, ‖g p‖ < 1) :
      ContinuousOn (fun p : ℂ × ℂ => coefficientFunction (A p.2) j (g p))
        ((τ.neck : Set ℂ) ×ˢ P) := by
    intro p hp
    have hAg : ContinuousWithinAt (fun q : ℂ × ℂ => (A q.2, g q)) ((τ.neck : Set ℂ) ×ˢ P) p :=
      ((hA.comp continuous_snd.continuousOn (fun q hq => hq.2)) p hp).prodMk (hg p hp)
    exact ContinuousAt.comp_continuousWithinAt
      (g := fun q : CoeffSpace × ℂ => coefficientFunction q.1 j q.2)
      (f := fun q : ℂ × ℂ => (A q.2, g q))
      (coefficientFunction_continuousAt j (A p.2) (hg1 p hp)) hAg
  have h₁ := hcf 0 Prod.fst continuous_fst.continuousOn (fun p hp => hp.1.2)
  have hsw : ContinuousOn (fun p : ℂ × ℂ => neckSwap τ p.1) ((τ.neck : Set ℂ) ×ˢ P) :=
    continuousOn_const.div continuous_fst.continuousOn hn
  have h₂ := hcf 1 (fun p => neckSwap τ p.1) hsw (fun p hp => (neckSwap_mem τ hp.1).2)
  unfold sewnDifferential
  exact ((continuousOn_const.div continuous_fst.continuousOn hn).add h₁).sub
    ((continuousOn_const.div (continuous_fst.continuousOn.pow 2)
      (fun p hp => pow_ne_zero 2 (hn p hp))).mul h₂)

end Joint

end ArithCoh.Jorgenson.Degeneration.KernelSewing
