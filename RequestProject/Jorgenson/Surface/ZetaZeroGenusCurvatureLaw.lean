module

public import RequestProject.Jorgenson.Surface.AtlasIndependencePartition
public import RequestProject.Jorgenson.Surface.AtlasPort.PartitionHeatTraceCoefficients
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions

/-!
# The heat-trace curvature densities obey the area-density Jacobian law

For a holomorphic change of coordinates `T` and a `C²` function `f`,
`Δ(f ∘ T) = |T'|² (Δ f) ∘ T` (`chartLap_comp_holomorphic`), and `log |T'|²` is harmonic.
Hence for any smooth area density `A` of a line atlas, the chart functions
`Δ_eucl log A_i` obey the Jacobian law of an area density (`areaLogDensityLaw`), and similarly
`Δ_eucl log H_i` for a line metric with holomorphic cocycle (`lineLogDensityLaw`).

Consequently the logarithmic heat coefficients `complexFibrePartitionHeatAreaLogIntegral`,
`complexFibrePartitionHeatLineLogIntegral` are family integrals that do not depend on the chosen
weight family (`areaLog_re_eq_familyIntegral`, `lineLog_re_eq_familyIntegral`).
-/

@[expose] public noncomputable section

open Set Filter Topology MeasureTheory
open scoped ContDiff Laplacian

set_option linter.unusedSectionVars false

namespace ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus

/-! ### The chart Laplacian -/

theorem chartLap_eq_laplacian (f : ℂ → ℝ) (x : ℂ) :
    chartHeatMetricJetLaplacian f x = Δ f x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply, chartHeatMetricJetLaplacian]

theorem chartLap_congr {f g : ℂ → ℝ} {x : ℂ} (h : f =ᶠ[𝓝 x] g) :
    chartHeatMetricJetLaplacian f x = chartHeatMetricJetLaplacian g x := by
  rw [chartLap_eq_laplacian, chartLap_eq_laplacian]
  exact (InnerProductSpace.laplacian_congr_nhds h).eq_of_nhds

/-- A bilinear form `Q` on `ℂ = ℝ²`: `Q(c,c) + Q(ci,ci) = |c|² (Q(1,1) + Q(i,i))`. -/
theorem bilinear_rotation (Q : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (c : ℂ) :
    Q c c + Q (c * Complex.I) (c * Complex.I) =
      Complex.normSq c * (Q 1 1 + Q Complex.I Complex.I) := by
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℝ, c = a • (1 : ℂ) + b • Complex.I :=
    ⟨c.re, c.im, by apply Complex.ext <;> simp⟩
  have hcI : (a • (1 : ℂ) + b • Complex.I) * Complex.I = (-b) • (1 : ℂ) + a • Complex.I := by
    apply Complex.ext <;> simp
  have hn : Complex.normSq (a • (1 : ℂ) + b • Complex.I) = a ^ 2 + b ^ 2 := by
    rw [Complex.normSq_apply]; simp; ring
  rw [hcI, hn]
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul]
  ring

theorem fderiv_holomorphic_eq {T : ℂ → ℂ} {w : ℂ} (hT : DifferentiableAt ℂ T w) :
    fderiv ℝ T w = ContinuousLinearMap.mul ℝ ℂ (deriv T w) := by
  have h := (hT.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv
  rw [h]
  ext u
  simp [mul_comm]

theorem hasFDerivAt_holomorphic {T : ℂ → ℂ} {w : ℂ} (hT : DifferentiableAt ℂ T w) :
    HasFDerivAt T (ContinuousLinearMap.mul ℝ ℂ (deriv T w)) w := by
  rw [← fderiv_holomorphic_eq hT]
  exact (hT.restrictScalars ℝ).hasFDerivAt

/-- **The Laplacian under a holomorphic change of variables**: `Δ(f ∘ T) = |T'|² (Δ f) ∘ T`. -/
theorem chartLap_comp_holomorphic {T : ℂ → ℂ} {f : ℂ → ℝ} {z : ℂ}
    (hT : AnalyticAt ℂ T z) (hf : ContDiffAt ℝ 2 f (T z)) :
    chartHeatMetricJetLaplacian (f ∘ T) z =
      Complex.normSq (deriv T z) * chartHeatMetricJetLaplacian f (T z) := by
  -- first derivative near `z`
  have hTev : ∀ᶠ w in 𝓝 z, AnalyticAt ℂ T w := hT.eventually_analyticAt
  have hfev : ∀ᶠ y in 𝓝 (T z), DifferentiableAt ℝ f y :=
    (hf.eventually (by simp)).mono fun y hy => hy.differentiableAt (by norm_num)
  have hfevT : ∀ᶠ w in 𝓝 z, DifferentiableAt ℝ f (T w) :=
    hT.differentiableAt.continuousAt.eventually hfev
  have hfirst : (fderiv ℝ (f ∘ T)) =ᶠ[𝓝 z]
      fun w => (fderiv ℝ f (T w)).comp (ContinuousLinearMap.mul ℝ ℂ (deriv T w)) := by
    filter_upwards [hTev, hfevT] with w hw hfw
    rw [fderiv_comp w hfw (hw.differentiableAt.restrictScalars ℝ),
      fderiv_holomorphic_eq hw.differentiableAt]
  rw [show chartHeatMetricJetLaplacian (f ∘ T) z =
      fderiv ℝ (fderiv ℝ (f ∘ T)) z 1 1 + fderiv ℝ (fderiv ℝ (f ∘ T)) z Complex.I Complex.I
    from rfl, hfirst.fderiv_eq]
  -- second derivative at `z`
  have hL : HasFDerivAt (fun w => fderiv ℝ f (T w))
      ((fderiv ℝ (fderiv ℝ f) (T z)).comp (ContinuousLinearMap.mul ℝ ℂ (deriv T z))) z := by
    have h1 : DifferentiableAt ℝ (fderiv ℝ f) (T z) :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact h1.hasFDerivAt.comp z (hasFDerivAt_holomorphic hT.differentiableAt)
  have hN : HasFDerivAt (fun w => ContinuousLinearMap.mul ℝ ℂ (deriv T w))
      ((ContinuousLinearMap.mul ℝ ℂ).comp
        (ContinuousLinearMap.mul ℝ ℂ (deriv (deriv T) z))) z :=
    (ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp z
      (hasFDerivAt_holomorphic hT.deriv.differentiableAt)
  rw [(hL.clm_comp hN).fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply']
  have hzero : fderiv ℝ f (T z) (deriv (deriv T) z * 1 * 1) +
      fderiv ℝ f (T z) (deriv (deriv T) z * Complex.I * Complex.I) = 0 := by
    rw [← map_add]
    have : deriv (deriv T) z * 1 * 1 + deriv (deriv T) z * Complex.I * Complex.I = 0 := by
      rw [mul_assoc, mul_assoc, Complex.I_mul_I]; ring
    rw [this, map_zero]
  have hrot := bilinear_rotation (fderiv ℝ (fderiv ℝ f) (T z)) (deriv T z)
  unfold chartHeatMetricJetLaplacian
  simp only [mul_one] at hzero ⊢
  linear_combination hzero + hrot

/-- `log |g|²` is harmonic for a nonvanishing holomorphic `g`. -/
theorem chartLap_log_normSq_eq_zero {g : ℂ → ℂ} {z : ℂ} (hg : AnalyticAt ℂ g z) (hz : g z ≠ 0) :
    chartHeatMetricJetLaplacian (fun w => Real.log (Complex.normSq (g w))) z = 0 := by
  have hfun : (fun w => Real.log (Complex.normSq (g w))) =
      (2 : ℝ) • (fun w => Real.log ‖g w‖) := by
    funext w
    simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_eq_norm_sq, Real.log_pow]
    push_cast
    ring
  have hh := (hg.harmonicAt_log_norm hz).const_smul (c := (2 : ℝ))
  rw [hfun, chartLap_eq_laplacian]
  exact hh.2.eq_of_nhds

/-! ### The Jacobian law of `Δ log` of a transforming density -/

/-- If `a(w) = |g(w)|² b(T w)` near `z` with `T`, `g` holomorphic, `g(z) ≠ 0`, and `b > 0`
smooth near `T z`, then `Δ log a (z) = |T'(z)|² (Δ log b)(T z)`. -/
theorem chartLap_log_transform {a b : ℂ → ℝ} {g T : ℂ → ℂ} {z : ℂ}
    (hT : AnalyticAt ℂ T z) (hg : AnalyticAt ℂ g z) (hgz : g z ≠ 0)
    (hb : ContDiffAt ℝ 2 b (T z)) (hbpos : 0 < b (T z))
    (hab : ∀ᶠ w in 𝓝 z, a w = Complex.normSq (g w) * b (T w)) :
    chartHeatMetricJetLaplacian (fun w => Real.log (a w)) z =
      Complex.normSq (deriv T z) * chartHeatMetricJetLaplacian (fun w => Real.log (b w)) (T z) := by
  have hbev : ∀ᶠ w in 𝓝 z, 0 < b (T w) :=
    hT.differentiableAt.continuousAt.eventually
      (hb.continuousAt.eventually (lt_mem_nhds hbpos))
  have hgev : ∀ᶠ w in 𝓝 z, g w ≠ 0 := hg.continuousAt.eventually_ne hgz
  have hlog : (fun w => Real.log (a w)) =ᶠ[𝓝 z]
      (fun w => Real.log (Complex.normSq (g w))) + (fun w => Real.log (b w)) ∘ T := by
    filter_upwards [hab, hbev, hgev] with w hw hbw hgw
    simp only [Pi.add_apply, Function.comp_apply, hw]
    rw [Real.log_mul (Complex.normSq_pos.mpr hgw).ne' hbw.ne']
  rw [chartLap_congr hlog]
  have hlb : ContDiffAt ℝ 2 (fun w => Real.log (b w)) (T z) := hb.log hbpos.ne'
  have h1 : ContDiffAt ℝ 2 (fun w => Real.log (Complex.normSq (g w))) z := by
    have hn : ContDiffAt ℝ 2 (fun w => Complex.normSq (g w)) z := by
      simp only [Complex.normSq_eq_norm_sq]
      exact (contDiff_norm_sq ℝ).contDiffAt.comp z
        ((hg.contDiffAt (n := 2)).restrict_scalars ℝ)
    exact hn.log (Complex.normSq_pos.mpr hgz).ne'
  have h2 : ContDiffAt ℝ 2 ((fun w => Real.log (b w)) ∘ T) z :=
    hlb.comp z ((hT.contDiffAt (n := 2)).restrict_scalars ℝ)
  rw [chartLap_eq_laplacian, h1.laplacian_add h2, ← chartLap_eq_laplacian,
    ← chartLap_eq_laplacian, chartLap_log_normSq_eq_zero hg hgz, zero_add,
    chartLap_comp_holomorphic hT hlb]


/-! ### The density laws on a line atlas -/

open AtlasIndependence

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

theorem chartLap_log_continuousOn {Ω : Set ℂ} (hΩ : IsOpen Ω) {f : ℂ → ℝ}
    (hf : ContDiffOn ℝ ∞ f Ω) (hpos : ∀ z ∈ Ω, 0 < f z) :
    ContinuousOn (chartHeatMetricJetLaplacian (fun w => Real.log (f w))) Ω := by
  have hl : ContDiffOn ℝ ∞ (fun w => Real.log (f w)) Ω := hf.log (fun z hz => (hpos z hz).ne')
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ (fun w => Real.log (f w))) Ω :=
    hl.fderiv_of_isOpen hΩ (by simp)
  have hdd : ContinuousOn (fderiv ℝ (fderiv ℝ (fun w => Real.log (f w)))) Ω :=
    hd.continuousOn_fderiv_of_isOpen hΩ (by simp)
  unfold chartHeatMetricJetLaplacian
  exact ((hdd.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((hdd.clm_apply continuousOn_const).clm_apply continuousOn_const)

/-- The chart curvature density `Δ_eucl log A_i` of an area density. -/
def areaLogDensity (A : ComplexFibreSmoothAreaDensity 𝔛) (i : 𝔛.ι) (z : ℂ) : ℝ :=
  chartHeatMetricJetLaplacian (fun w => Real.log (A.weight i w)) z

/-- The chart curvature density `Δ_eucl log H_i` of a line metric. -/
def lineLogDensity (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (i : 𝔛.ι) (z : ℂ) : ℝ :=
  chartHeatMetricJetLaplacian (fun w => Real.log (H.weight i w)) z

theorem areaLogDensityLaw (A : ComplexFibreSmoothAreaDensity 𝔛) :
    DensityLaw 𝔛 (areaLogDensity 𝔛 A) := by
  refine ⟨fun i => chartLap_log_continuousOn (complexFibreLineFrameChart 𝔛 i).open_target
    (A.smooth i) (A.positive i), ?_⟩
  intro i j z hz
  set T := (complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)
  have hTa : AnalyticAt ℂ T z := 𝔛.transition_analytic i j z hz
  have hTz : T z ∈ (complexFibreLineFrameChart 𝔛 j).target := (T.map_source hz).1
  have hlaw := A.transition i j z hz
  have hAi : 0 < A.weight i z := A.positive i z hz.1
  have hAj : 0 < A.weight j (T z) := A.positive j (T z) hTz
  have hg : deriv T z ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hlaw
    exact hAi.ne' hlaw
  have hb : ContDiffAt ℝ 2 (A.weight j) (T z) :=
    ((A.smooth j).contDiffAt ((complexFibreLineFrameChart 𝔛 j).open_target.mem_nhds hTz)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hab : ∀ᶠ w in 𝓝 z, A.weight i w = Complex.normSq (deriv T w) * A.weight j (T w) := by
    filter_upwards [T.open_source.mem_nhds hz] with w hw
    exact A.transition i j w hw
  exact chartLap_log_transform hTa hTa.deriv hg hb hAj hab

theorem lineLogDensityLaw (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) :
    DensityLaw 𝔛 (lineLogDensity 𝔛 H) := by
  refine ⟨fun i => chartLap_log_continuousOn (complexFibreLineFrameChart 𝔛 i).open_target
    (H.smooth i) (H.positive i), ?_⟩
  intro i j z hz
  set T := (complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)
  set U := (complexFibreLineFrameChart 𝔛 j).symm.trans (complexFibreLineFrameChart 𝔛 i)
  have hTa : AnalyticAt ℂ T z := 𝔛.transition_analytic i j z hz
  have hTz : T z ∈ (complexFibreLineFrameChart 𝔛 j).target := (T.map_source hz).1
  have hU : ∀ w ∈ T.source, T w ∈ U.source := by
    intro w hw
    refine ⟨(T.map_source hw).1, ?_⟩
    have h2 : (complexFibreLineFrameChart 𝔛 i).symm w ∈ (complexFibreLineFrameChart 𝔛 j).source :=
      hw.2
    show (complexFibreLineFrameChart 𝔛 j).symm (T w) ∈ (complexFibreLineFrameChart 𝔛 i).source
    have hTw : T w = (complexFibreLineFrameChart 𝔛 j) ((complexFibreLineFrameChart 𝔛 i).symm w) :=
      rfl
    rw [hTw, (complexFibreLineFrameChart 𝔛 j).left_inv h2]
    exact (complexFibreLineFrameChart 𝔛 i).map_target hw.1
  set g := fun w => complexFibreLineFrameCoefficient 𝔛 j i (T w)
  have hga : AnalyticAt ℂ g z :=
    (𝔛.coeff_analytic j i (T z) (hU z hz)).comp hTa
  have hlaw := H.transition i j z hz
  have hHi : 0 < H.weight i z := H.positive i z hz.1
  have hHj : 0 < H.weight j (T z) := H.positive j (T z) hTz
  have hg : g z ≠ 0 := by
    intro h0
    change complexFibreLineFrameCoefficient 𝔛 j i (T z) = 0 at h0
    rw [h0, map_zero, zero_mul] at hlaw
    exact hHi.ne' hlaw
  have hb : ContDiffAt ℝ 2 (H.weight j) (T z) :=
    ((H.smooth j).contDiffAt ((complexFibreLineFrameChart 𝔛 j).open_target.mem_nhds hTz)).of_le
      (WithTop.coe_le_coe.mpr le_top)
  have hab : ∀ᶠ w in 𝓝 z, H.weight i w = Complex.normSq (g w) * H.weight j (T w) := by
    filter_upwards [T.open_source.mem_nhds hz] with w hw
    exact H.transition i j w hw
  exact chartLap_log_transform hTa hga hg hb hHj hab

/-! ### The logarithmic heat coefficients as family integrals -/

theorem partitionIntegral_re (P : ComplexFibreFiniteFramePartition 𝔛) (D : 𝔛.ι → ℂ → ℝ) :
    (∑ i : P.frames, ∫ z : ℂ, complexFibrePartitionComplexWeightTest 𝔛 P i z * (D i.val z : ℂ)).re =
      (ChartWeightFamily.ofPartition 𝔛 P).familyIntegral D := by
  rw [Complex.re_sum]
  unfold ChartWeightFamily.familyIntegral
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (fun z : ℂ => complexFibrePartitionComplexWeightTest 𝔛 P i z * (D i.val z : ℂ)) =
      fun z => (((ChartWeightFamily.ofPartition 𝔛 P).chartWeight i z * D i.val z : ℝ) : ℂ) := by
    funext z
    push_cast
    rfl
  rw [h, integral_complex_ofReal, Complex.ofReal_re]
  rfl

/-- The area-log heat coefficient is the family integral of the curvature density, for **any**
weight family. -/
theorem areaLog_re_eq_familyIntegral (P : ComplexFibreFiniteFramePartition 𝔛)
    (A : ComplexFibreSmoothAreaDensity 𝔛) (F : ChartWeightFamily 𝔛) :
    (complexFibrePartitionHeatAreaLogIntegral 𝔛 P A).re = F.familyIntegral (areaLogDensity 𝔛 A) := by
  rw [← (ChartWeightFamily.ofPartition 𝔛 P).familyIntegral_eq F (areaLogDensityLaw 𝔛 A),
    ← partitionIntegral_re]
  rfl

/-- The line-log heat coefficient is the family integral of the line curvature density, for
**any** weight family. -/
theorem lineLog_re_eq_familyIntegral (P : ComplexFibreFiniteFramePartition 𝔛)
    (H : ComplexFibreSmoothLineCoefficientMetric 𝔛) (F : ChartWeightFamily 𝔛) :
    (complexFibrePartitionHeatLineLogIntegral 𝔛 P H).re = F.familyIntegral (lineLogDensity 𝔛 H) := by
  rw [← (ChartWeightFamily.ofPartition 𝔛 P).familyIntegral_eq F (lineLogDensityLaw 𝔛 H),
    ← partitionIntegral_re]
  rfl

end ArithCoh.Archimedean.AtlasPort.ZetaZeroGenus
