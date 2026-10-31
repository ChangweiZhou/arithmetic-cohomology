module

public import RequestProject.Theta.Surface.ChainJacobian
public import RequestProject.Theta.Analytic.ThetaCurvaturePullback

/-!
# T1-Θ input (p.397) on the surface: the curvature of `φ^*‖θ‖`, `φ(P) = AJ(P) + e`

* `NondegChainMarking.abelJacobi_chart_lift`: on a chart disc, `AJ ∘ φᵢ⁻¹ = [F]` with `F′ = (ω_j)_j`
  (the A-normalised basis in the chart `i`).
* **`NondegChainMarking.laplacian_log_thetaNormJac_abelJacobi`**: if `‖θ‖(AJ(P) + e) ≠ 0` at
  `P = φᵢ⁻¹ z`, then in the chart coordinate
  `Δ_t log ‖θ‖(AJ(φᵢ⁻¹(z + t)) + e)|₀ = −2π (ᵗ(Re ω) Y⁻¹ (Re ω) + ᵗ(Im ω) Y⁻¹ (Im ω))`, `ω = (ω_j(z))_j`.
  This is p.397's "the pullback via φ of its curvature form is `Σ_j p^*ω_j ∧ conj(p^*ω_j)`" for one
  factor (`r = 1`), with the A-normalised basis and the metric `Y⁻¹` in place of an orthonormal basis.
-/

@[expose] public noncomputable section

open Set Complex Matrix Filter
open scoped Topology Laplacian

set_option linter.unusedSectionVars false

namespace ArithCoh.Theta

open ArithCoh.Jorgenson.Surface ArithCoh.Jorgenson.Degeneration.Conformal
  ArithCoh.Jorgenson.Degeneration.Differentials

universe u w

variable {M : Type u} [TopologicalSpace M] {S : FiniteHolAtlas M}
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
variable [CompactSpace M] [T2Space M] [PreconnectedSpace M]

namespace NondegChainMarking

/-- On a chart disc the Abel–Jacobi map is `[F]` with `F′ = (ω_j)_j`. -/
theorem abelJacobi_chart_lift (m : NondegChainMarking S κ) (p₀ : M) (i : S.ι) {p : M}
    (hp : p ∈ (S.chart i).source) {r : ℝ}
    (hball : Metric.ball (S.chart i p) r ⊆ (S.chart i).target) :
    ∃ F : ℂ → κ → ℂ, (∀ z ∈ Metric.ball (S.chart i p) r,
      HasDerivAt F (fun j => (m.normalizedBasis j).1 i z) z) ∧
      ∀ z ∈ Metric.ball (S.chart i p) r,
        m.abelJacobi p₀ ((S.chart i).symm z) = Jac.mk _ (F z) := by
  set f := m.normalizedBasis
  set B := Metric.ball (S.chart i p) r
  have hw : DifferentiableOn ℂ (fun z => fun j => (f j).1 i z) B :=
    differentiableOn_pi.2 fun j => ((f j).2.1 i).mono hball
  obtain ⟨F, hF⟩ := hw.isExactOn_ball
  obtain ⟨n, C, hs, hf⟩ := exists_chartChain (S := S) p₀ p
  refine ⟨fun z => abelJacobiVec f C - F (S.chart i p) + F z, fun z hz => ?_, fun z' hz' => ?_⟩
  · exact (hF z hz).const_add _
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg hz'
  have hc : S.chart i p ∈ B := Metric.mem_ball_self hr
  have hmem := segCurve_mem_ball hc hz'
  have hjoin : C.finish = (S.chart i).symm (segCurve (S.chart i p) z' 0) := by
    simp [segCurve, hf, (S.chart i).left_inv hp]
  set C' := C.appendSegment i (segCurve (S.chart i p) z') (contDiff_segCurve _ _)
    (hmem.mono_right hball) hjoin
  have hfin : C'.finish = (S.chart i).symm z' := by simp [C', segCurve]
  rw [← hfin, m.abelJacobi_eq p₀ C' (by simp [C', hs])]
  congr 1
  funext j
  simp only [abelJacobiVec, chartChainIntegral, LinearMap.coe_mk, AddHom.coe_mk, C',
    ChartChain.appendSegment_integral, Pi.add_apply, Pi.sub_apply]
  have hseg := integral_segCurve_primitive (E := ℂ) (g := fun z => (f j).1 i z)
    (G := fun z => F z j) (fun w hw => hasDerivAt_pi.1 (hF w hw) j)
    (((f j).2.1 i).continuousOn.mono hball) hc hz'
  rw [period]
  simp only [coefficient_holFormToDifferential]
  rw [hseg]
  ring

/-- **The curvature of `φ^*‖θ‖`** for `φ(P) = AJ(P) + e` (p.397, one factor), in a chart. -/
theorem laplacian_log_thetaNormJac_abelJacobi (m : NondegChainMarking S κ) (p₀ : M) (i : S.ι)
    {z : ℂ} (hz : z ∈ (S.chart i).target) (e : κ → ℂ)
    (hθ : letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
      thetaNormJac m.periodMatrix (m.abelJacobi p₀ ((S.chart i).symm z) + Jac.mk _ e) ≠ 0) :
    letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
    Δ (fun t : ℂ => Real.log (thetaNormJac m.periodMatrix
        (m.abelJacobi p₀ ((S.chart i).symm (z + t)) + Jac.mk _ e))) 0 =
      -2 * Real.pi *
        (thetaBil m.periodMatrix (fun j => ((m.normalizedBasis j).1 i z).re)
            (fun j => ((m.normalizedBasis j).1 i z).re) +
          thetaBil m.periodMatrix (fun j => ((m.normalizedBasis j).1 i z).im)
            (fun j => ((m.normalizedBasis j).1 i z).im)) := by
  letI : Fact (IsSiegel m.periodMatrix) := ⟨m.isSiegel⟩
  have hp : (S.chart i).symm z ∈ (S.chart i).source := (S.chart i).map_target hz
  have hcz : S.chart i ((S.chart i).symm z) = z := (S.chart i).right_inv hz
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (S.chart i).open_target z hz
  have hball' : Metric.ball (S.chart i ((S.chart i).symm z)) r ⊆ (S.chart i).target := by
    rwa [hcz]
  obtain ⟨F, hF, hAJ⟩ := m.abelJacobi_chart_lift p₀ i hp hball'
  rw [hcz] at hF hAJ
  set L : ℂ → κ → ℂ := fun t => F (z + t) + e
  have hLd : ∀ᶠ t in 𝓝 (0 : ℂ), DifferentiableAt ℂ L t := by
    have : ∀ᶠ t in 𝓝 (0 : ℂ), z + t ∈ Metric.ball z r := by
      have hc : Continuous fun t : ℂ => z + t := continuous_const.add continuous_id
      exact hc.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds z hr)
    filter_upwards [this] with t ht
    exact ((hF _ ht).differentiableAt.comp t (differentiableAt_id.const_add z)).add_const e
  have hLa : AnalyticAt ℂ L 0 := Complex.analyticAt_iff_eventually_differentiableAt.2 hLd
  have hderiv : deriv L 0 = fun j => (m.normalizedBasis j).1 i z := by
    have h1 := (hF (z + 0) (by simpa using Metric.mem_ball_self hr)).comp_add_const 0 z
    simp only [add_zero] at h1
    have h2 : HasDerivAt (fun t => F (z + t)) (fun j => (m.normalizedBasis j).1 i z) 0 := by
      have := (hF z (Metric.mem_ball_self hr)).comp (0 : ℂ) ((hasDerivAt_id (0 : ℂ)).const_add z)
      simpa using this
    exact (h2.add_const e).deriv
  have hθL : riemannTheta m.periodMatrix (L 0) ≠ 0 := by
    intro h0
    apply hθ
    have : m.abelJacobi p₀ ((S.chart i).symm z) + Jac.mk _ e = Jac.mk _ (L 0) := by
      simp only [L, add_zero, map_add, hAJ z (Metric.mem_ball_self hr)]
    rw [this, thetaNormJac_eq_zero_iff, mk_mem_thetaDivisor_iff m.isSiegel.1]
    exact h0
  have hev : (fun t : ℂ => Real.log (thetaNormJac m.periodMatrix
      (m.abelJacobi p₀ ((S.chart i).symm (z + t)) + Jac.mk _ e))) =ᶠ[𝓝 0]
      fun t => Real.log (thetaNorm m.periodMatrix (L t)) := by
    have : ∀ᶠ t in 𝓝 (0 : ℂ), z + t ∈ Metric.ball z r := by
      have hc : Continuous fun t : ℂ => z + t := continuous_const.add continuous_id
      exact hc.continuousAt.preimage_mem_nhds (by simpa using Metric.ball_mem_nhds z hr)
    filter_upwards [this] with t ht
    rw [hAJ _ ht, ← map_add]
    rfl
  rw [(laplacian_congr_nhds hev).self_of_nhds, laplacian_log_thetaNorm_comp m.isSiegel hLa hθL,
    hderiv]

end NondegChainMarking

end ArithCoh.Theta
