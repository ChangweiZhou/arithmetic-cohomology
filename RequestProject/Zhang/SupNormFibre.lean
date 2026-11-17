import RequestProject.Zhang.SupNormGlobal
import RequestProject.Archimedean.ComplexFibreGlobalAreaCompactChart

/-!
# Discharging the chart comparison `hcomp` on the actual complex fibres

`sup_le_L2_atlas` (SupNormGlobal.lean) takes as hypothesis `hcomp` that the
Lebesgue integral of the pointwise norm over a small chart disc is bounded by
`C_A` times the global `L²` integral. On the actual fibre `X_σ` with the
area measure `μ_A = complexFibreGlobalAreaMeasure … P A` this is a
consequence of the branch's localization of the global area integral to a
single chart,

  `complexFibreGlobalAreaMeasure_closedDisk_integral`
  (RequestProject/Archimedean/ComplexFibreGlobalAreaCompactChart.lean):
  `∫_{φ⁻¹(B̄(c,r))} F dμ_A = ∫_{B̄(c,r)} A_j(z) F(φ⁻¹ z) dz`,

together with a positive lower bound of the density `A_j` on the compact
disc (`exists_pos_le_weight`, from continuity and compactness). We prove

* **`chart_ball_integral_le_global`**: for `N ≥ 0` continuous on `X_σ`,
  `∫_{B(c,ρ)} N(φ_j⁻¹ z) dz ≤ a⁻¹ ∫_{X_σ} N dμ_A` for `ρ ≤ r`, where `a > 0`
  bounds `A_j` from below on `B̄(c,r) ⊆ target φ_j`;
* **`sup_le_L2_frameAtlas`**: the global estimate `sup_le_L2_atlas` on the
  actual frame atlas, with `hcomp` replaced by this proved comparison: only
  the finite cover of `X_σ` by chart pieces with a uniform margin `r₀`
  (discs `B̄(φ_i x, r₀)` inside the chart targets), a uniform lower bound
  `a` of the density on them, holomorphy and uniform Lipschitz bounds of the
  local data remain as hypotheses.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Set Filter Real

namespace ArithCoh.Zhang

open AlgebraicGeometry NumberField ArithCoh.Curves ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)} {L : C.X.Modules}

local instance supNormFibreTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance supNormFibreMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance supNormFibreBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

/-- A smooth positive area density is bounded below on a compact disc inside a chart. -/
theorem exists_pos_le_weight (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (j : ComplexFibreLineFrameChartIndex C σ L) (c : ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hB : closedBall c r ⊆ (complexFibreLineFrameChart C σ hSmooth L j).target) :
    ∃ a > 0, ∀ z ∈ closedBall c r, a ≤ A.weight j z := by
  have hcont : ContinuousOn (A.weight j) (closedBall c r) :=
    (A.smooth j).continuousOn.mono hB
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_closedBall c r).exists_isMinOn
    ⟨c, mem_closedBall_self hr⟩ hcont
  exact ⟨A.weight j z₀, A.positive j z₀ (hB hz₀), fun z hz => hmin hz⟩

/-- **The chart comparison on the actual fibre.** -/
theorem chart_ball_integral_le_global (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (j : ComplexFibreLineFrameChartIndex C σ L) (c : ℂ) {r ρ a : ℝ} (hρr : ρ ≤ r)
    (hB : closedBall c r ⊆ (complexFibreLineFrameChart C σ hSmooth L j).target)
    (ha : 0 < a) (haw : ∀ z ∈ closedBall c r, a ≤ A.weight j z)
    (N : ComplexRationalPoint C σ → ℝ) (hN : Continuous N) (hN0 : ∀ p, 0 ≤ N p) :
    ∫ z in ball c ρ, N ((complexFibreLineFrameChart C σ hSmooth L j).symm z) ≤
      a⁻¹ * ∫ p, N p ∂complexFibreGlobalAreaMeasure C σ hSmooth L P A := by
  set φ := complexFibreLineFrameChart C σ hSmooth L j
  set μ := complexFibreGlobalAreaMeasure C σ hSmooth L P A
  haveI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth L P A
  have hcontB : ContinuousOn (fun z => N (φ.symm z)) (closedBall c r) :=
    hN.comp_continuousOn (φ.symm.continuousOn.mono hB)
  have hwB : ContinuousOn (A.weight j) (closedBall c r) := (A.smooth j).continuousOn.mono hB
  have hintB : ∀ {g : ℂ → ℝ}, ContinuousOn g (closedBall c r) → IntegrableOn g (closedBall c r) :=
    fun hg => hg.integrableOn_compact (isCompact_closedBall c r)
  -- the global localization, in real form
  have hloc := complexFibreGlobalAreaMeasure_closedDisk_integral C σ hSmooth L P A
    (fun p => (N p : ℂ)) (Complex.continuous_ofReal.comp hN) j c r hB
  have hloc' : ∫ p in φ.symm '' closedBall c r, N p ∂μ =
      ∫ z in closedBall c r, A.weight j z * N (φ.symm z) := by
    have h1 : (∫ p in φ.symm '' closedBall c r, (N p : ℂ) ∂μ) =
        ((∫ p in φ.symm '' closedBall c r, N p ∂μ : ℝ) : ℂ) := integral_ofReal
    have h2 : (∫ z in closedBall c r, (A.weight j z : ℂ) * (N (φ.symm z) : ℂ)) =
        ((∫ z in closedBall c r, A.weight j z * N (φ.symm z) : ℝ) : ℂ) := by
      calc (∫ z in closedBall c r, (A.weight j z : ℂ) * (N (φ.symm z) : ℂ))
          = ∫ z in closedBall c r, ((A.weight j z * N (φ.symm z) : ℝ) : ℂ) := by
            congr 1; funext z; push_cast; rfl
        _ = _ := integral_ofReal
    have := hloc
    rw [h1, h2] at this
    exact_mod_cast this
  calc ∫ z in ball c ρ, N (φ.symm z)
      ≤ ∫ z in closedBall c r, N (φ.symm z) := by
        refine setIntegral_mono_set (hintB hcontB) ?_ ?_
        · exact Eventually.of_forall fun z => hN0 _
        · exact Eventually.of_forall (ball_subset_closedBall.trans (closedBall_subset_closedBall hρr))
    _ ≤ ∫ z in closedBall c r, a⁻¹ * (A.weight j z * N (φ.symm z)) := by
        refine setIntegral_mono_on (hintB hcontB) (hintB (continuousOn_const.mul (hwB.mul hcontB)))
          measurableSet_closedBall fun z hz => ?_
        have h0 := hN0 (φ.symm z)
        have hw := haw z hz
        rw [← mul_assoc]
        have : 1 ≤ a⁻¹ * A.weight j z := by
          rw [inv_mul_eq_div, le_div_iff₀ ha]; linarith
        nlinarith
    _ = a⁻¹ * ∫ p in φ.symm '' closedBall c r, N p ∂μ := by rw [integral_const_mul, hloc']
    _ ≤ a⁻¹ * ∫ p, N p ∂μ := by
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr ha.le)
        exact setIntegral_le_integral (complexFibreGlobalAreaMeasure_integrable C σ hSmooth L P A
          _ (Complex.continuous_ofReal.comp hN) |>.re |>.congr (Eventually.of_forall
            fun p => by simp)) (Eventually.of_forall hN0)

/-- **Sup norm vs `L²` on the actual fibre, polynomially in `n`.** For a
section of `L^{⊗ n} ⊗ M` on `X_σ` with continuous pointwise norm `N`,
given by chart data `f_i, φ_i, ψ_i` on finitely many frame charts whose pieces
`K_i` cover `X_σ`, with discs of radius `r₀` around `φ_i(K_i)` inside the
chart targets, a lower bound `a` of the area density on them, holomorphy and
uniform Lipschitz bounds: `N(x) ≤ n² e^{Λ₁+Λ₂} (π a)⁻¹ ∫ N dμ_A` for
`1/n < r₀`. The comparison `hcomp` of `sup_le_L2_atlas` is now proved. -/
theorem sup_le_L2_frameAtlas (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) {ι : Type*}
    (j : ι → ComplexFibreLineFrameChartIndex C σ L) (Kset : ι → Set (ComplexRationalPoint C σ))
    (hcover : ∀ x, ∃ i, x ∈ Kset i)
    (hK : ∀ i, Kset i ⊆ (complexFibreLineFrameChart C σ hSmooth L (j i)).source)
    (n : ℕ) (hn : 0 < n) (r₀ : ℝ) (hr₀ : (n : ℝ)⁻¹ < r₀)
    (hB : ∀ i, ∀ x ∈ Kset i, closedBall (complexFibreLineFrameChart C σ hSmooth L (j i) x) r₀ ⊆
      (complexFibreLineFrameChart C σ hSmooth L (j i)).target)
    (a : ℝ) (ha : 0 < a) (haw : ∀ i, ∀ x ∈ Kset i,
      ∀ z ∈ closedBall (complexFibreLineFrameChart C σ hSmooth L (j i) x) r₀, a ≤ A.weight (j i) z)
    (f : ι → ℂ → ℂ) (φ ψ : ι → ℂ → ℝ) (Λ₁ Λ₂ : ℝ) (hΛ₁ : 0 ≤ Λ₁) (hΛ₂ : 0 ≤ Λ₂)
    (N : ComplexRationalPoint C σ → ℝ) (hNc : Continuous N) (hN0 : ∀ p, 0 ≤ N p)
    (hN : ∀ i, ∀ z ∈ (complexFibreLineFrameChart C σ hSmooth L (j i)).target,
      N ((complexFibreLineFrameChart C σ hSmooth L (j i)).symm z) =
        ‖f i z‖ ^ 2 * exp (-(n * φ i z + ψ i z)))
    (hhol : ∀ i, ∀ x ∈ Kset i, DifferentiableOn ℂ (f i)
      (ball (complexFibreLineFrameChart C σ hSmooth L (j i) x) r₀))
    (hφc : ∀ i, ∀ x ∈ Kset i, ContinuousOn (φ i)
      (closedBall (complexFibreLineFrameChart C σ hSmooth L (j i) x) r₀))
    (hψc : ∀ i, ∀ x ∈ Kset i, ContinuousOn (ψ i)
      (closedBall (complexFibreLineFrameChart C σ hSmooth L (j i) x) r₀))
    (hφ : ∀ i, ∀ x ∈ Kset i, ∀ z ∈ ball (complexFibreLineFrameChart C σ hSmooth L (j i) x) r₀,
      |φ i z - φ i (complexFibreLineFrameChart C σ hSmooth L (j i) x)| ≤
        Λ₁ * ‖z - complexFibreLineFrameChart C σ hSmooth L (j i) x‖)
    (hψ : ∀ i, ∀ x ∈ Kset i, ∀ z ∈ ball (complexFibreLineFrameChart C σ hSmooth L (j i) x) r₀,
      |ψ i z - ψ i (complexFibreLineFrameChart C σ hSmooth L (j i) x)| ≤
        Λ₂ * ‖z - complexFibreLineFrameChart C σ hSmooth L (j i) x‖) :
    ∀ x, N x ≤ (n : ℝ) ^ 2 * (exp (Λ₁ + Λ₂) / π * a⁻¹) *
      ∫ p, N p ∂complexFibreGlobalAreaMeasure C σ hSmooth L P A := by
  set φc := fun i => complexFibreLineFrameChart C σ hSmooth L (j i)
  refine sup_le_L2_atlas (complexFibreGlobalAreaMeasure C σ hSmooth L P A) Kset hcover
    (fun i => φc i) n hn r₀ hr₀ f φ ψ Λ₁ Λ₂ a⁻¹ hΛ₁ hΛ₂ N ?_ hhol hφc hψc hφ hψ ?_
  · intro i x hx
    have hx' := hK i hx
    have := hN i (φc i x) ((φc i).map_source hx')
    rwa [(φc i).left_inv hx'] at this
  · intro i x hx
    have hcomp := chart_ball_integral_le_global P A (j i) (φc i x) hr₀.le (hB i x hx) ha
      (haw i x hx) N hNc hN0
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_ball fun z hz => ?_)) hcomp
    have hz : z ∈ (φc i).target := hB i x hx (ball_subset_closedBall
      (ball_subset_ball hr₀.le hz))
    exact (hN i z hz).symm

end ArithCoh.Zhang
