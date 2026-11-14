module

public import RequestProject.Theta.SpinRefine.GaugeEnergy

/-!
# The gauge isomorphism preserves both energies; constant metric scaling

`gaugeEnergyEquiv`: with `H = H' · |s|²` on the chart targets, `f ↦ f · s` is an
`EnergySectionEquiv` from `(𝔛, P, A, H)` to `(withCoeff 𝔛 g, P, A, H')` (same partition and area,
re-typed). Pointwise on the targets `|f s|² H' = |f|² H` and `∂̄(f s) = (∂̄ f) s`; off the targets
both coefficients vanish. Hence `spectralInvariants_gauge`.

`spectralInvariants_metric_scale`: `H = c · H'` (`c > 0` constant) on the targets — the case
`g = 𝔛.coeff`, `s ≡ √c` — gives the same ζ-determinant, `ζ(0)`, zero modes, `log det(4Δ)` and
structure constant.
-/

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff
open ArithCoh.Archimedean.AtlasPort ArithCoh.Archimedean.AtlasPort.AtlasIndependence

namespace ArithCoh.Theta.SpinRefine.Gauge

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] {𝔛 : LineAtlas 𝔐}
  {g : 𝔛.ι → 𝔛.ι → ℂ → ℂ}
  {g_zero : ∀ i j z, z ∉ ((𝔛.chart i).symm.trans (𝔛.chart j)).source → g i j z = 0}
  {g_an : ∀ i j, AnalyticOnNhd ℂ (g i j) ((𝔛.chart i).symm.trans (𝔛.chart j)).source}
  {g_self : ∀ i z, z ∈ (𝔛.chart i).target → g i i z = 1}
  {g_comp : ∀ i j k z, z ∈ ((𝔛.chart i).symm.trans (𝔛.chart j)).source →
      (𝔛.chart i).symm z ∈ (𝔛.chart k).source →
        g i j z * g j k (((𝔛.chart i).symm.trans (𝔛.chart j)) z) = g i k z}
  (s : 𝔛.ι → ℂ → ℂ) (hs : ∀ i, DifferentiableOn ℂ (s i) (𝔛.chart i).target)
  (hs0 : ∀ i z, z ∈ (𝔛.chart i).target → s i z ≠ 0)
  (hrel : ∀ i j z, z ∈ ((𝔛.chart i).symm.trans (𝔛.chart j)).source →
    g i j z * s j (((𝔛.chart i).symm.trans (𝔛.chart j)) z) = s i z * 𝔛.coeff i j z)

local notation "𝔛'" => withCoeff 𝔛 g g_zero g_an g_self g_comp
local notation "Φ" => gaugeSectionEquiv (g_zero := g_zero) (g_an := g_an) (g_self := g_self)
  (g_comp := g_comp) s hs hs0 hrel

theorem coeff_gauge (f : SmoothSection 𝔛) (i : 𝔛.ι) (z : ℂ) :
    complexFibreOriginalLineCoefficient 𝔛' (Φ f) i z =
      complexFibreOriginalLineCoefficient 𝔛 f i z * s i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · have hz' : z ∈ (complexFibreLineFrameChart 𝔛' i).target := hz
    rw [complexFibreOriginalLineCoefficient, dif_pos hz', complexFibreOriginalLineCoefficient,
      dif_pos hz]
    rfl
  · have hz' : z ∉ (complexFibreLineFrameChart 𝔛' i).target := hz
    rw [complexFibreOriginalLineCoefficient, dif_neg hz', complexFibreOriginalLineCoefficient,
      dif_neg hz, zero_mul]

theorem dbarCoeff_gauge (f : SmoothSection 𝔛) (i : 𝔛.ι) (z : ℂ) :
    complexFibreOriginalLineDbarCoefficient 𝔛' (Φ f) i z =
      complexFibreOriginalLineDbarCoefficient 𝔛 f i z * s i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · have hz' : z ∈ (complexFibreLineFrameChart 𝔛' i).target := hz
    rw [complexFibreOriginalLineDbarCoefficient_eq_representative 𝔛 f i hz,
      complexFibreOriginalLineDbarCoefficient, dif_pos hz']
    set F := complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f i
    have hF : ∀ w : {w : ℂ // w ∈ (complexFibreOpenLineFrameChart 𝔛' ⊤ i).target},
        (fun w => F w * s i w) w.val = (Φ f).val i w := fun w => by
      exact congrArg (· * s i w.val) ((complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f i).2 w)
    rw [complexFibreOpenLineDbar_apply_of_representative 𝔛' ⊤ (Φ f) i (fun w => F w * s i w) z hF]
    have hFd : DifferentiableAt ℝ F z :=
      (complexFibreOpenLineZeroRepresentative_contDiffAt 𝔛 ⊤ f i z ⟨hz, mem_univ _⟩).differentiableAt
        (by simp)
    have hsd : HasDerivAt (s i) (deriv (s i) z) z :=
      ((hs i).differentiableAt ((𝔛.chart i).open_target.mem_nhds hz)).hasDerivAt
    simp only [ArithCoh.Archimedean.localDbarForm, ArithCoh.Archimedean.form01,
      ContinuousLinearMap.smul_apply, ArithCoh.Archimedean.dbarz_apply, star_one, smul_eq_mul,
      mul_one]
    exact ArithCoh.Archimedean.localDbar_mul_of_hasDerivAt hFd hsd
  · have hz' : z ∉ (complexFibreLineFrameChart 𝔛' i).target := hz
    rw [complexFibreOriginalLineDbarCoefficient, dif_neg hz', complexFibreOriginalLineDbarCoefficient,
      dif_neg hz, zero_mul]

omit [CompactSpace 𝔐] [T2Space 𝔐] in
theorem coeff_off {f : SmoothSection 𝔛} {i : 𝔛.ι} {z : ℂ}
    (hz : z ∉ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreOriginalLineCoefficient 𝔛 f i z = 0 := by
  classical
  rw [complexFibreOriginalLineCoefficient, dif_neg hz]

theorem dbarCoeff_off {f : SmoothSection 𝔛} {i : 𝔛.ι} {z : ℂ}
    (hz : z ∉ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreOriginalLineDbarCoefficient 𝔛 f i z = 0 := by
  classical
  rw [complexFibreOriginalLineDbarCoefficient, dif_neg hz]

variable (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

theorem scalarEnergy_gauge (H' : ComplexFibreSmoothLineCoefficientMetric 𝔛')
    (hH : ∀ i z, z ∈ (𝔛.chart i).target → H.weight i z = H'.weight i z * Complex.normSq (s i z)) (f : SmoothSection 𝔛) :
    complexFibreIntegratedScalarEnergy 𝔛' (castPartition P) (castArea A) H' (Φ f) =
      complexFibreIntegratedScalarEnergy 𝔛 P A H f := by
  unfold complexFibreIntegratedScalarEnergy
  refine Finset.sum_congr rfl fun k _ => congrArg (fun F : ℂ → ℝ => ∫ z, F z) (funext fun z => ?_)
  unfold complexFibreSupportedScalarEnergyDensity complexFibreLineScalarEnergyDensity
  rw [coeff_gauge]
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 k.val).target
  · rw [hH _ z hz, Complex.normSq_mul]
    change complexFibrePartitionChartWeight 𝔛 P k z * (A.weight k.val z * _) = _
    ring
  · rw [coeff_off hz, zero_mul]
    simp

theorem dbarEnergy_gauge (H' : ComplexFibreSmoothLineCoefficientMetric 𝔛')
    (hH : ∀ i z, z ∈ (𝔛.chart i).target → H.weight i z = H'.weight i z * Complex.normSq (s i z)) (f : SmoothSection 𝔛) :
    complexFibreIntegratedDbarEnergy 𝔛' (castPartition P) H' (Φ f) =
      complexFibreIntegratedDbarEnergy 𝔛 P H f := by
  unfold complexFibreIntegratedDbarEnergy
  refine Finset.sum_congr rfl fun k _ => congrArg (fun F : ℂ → ℝ => ∫ z, F z) (funext fun z => ?_)
  unfold complexFibreSupportedDbarEnergyDensity complexFibreLineDbarEnergyDensity
  rw [dbarCoeff_gauge]
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 k.val).target
  · rw [hH _ z hz, Complex.normSq_mul]
    change complexFibrePartitionChartWeight 𝔛 P k z * _ = _
    ring
  · rw [dbarCoeff_off hz, zero_mul]
    simp

/-- **The gauge energy equivalence.** -/
def gaugeEnergyEquiv (H' : ComplexFibreSmoothLineCoefficientMetric 𝔛')
    (hH : ∀ i z, z ∈ (𝔛.chart i).target → H.weight i z = H'.weight i z * Complex.normSq (s i z)) :
    EnergySectionEquiv 𝔛 P A H 𝔛' (castPartition P) (castArea A) H' where
  toEquiv := Φ
  scalarEnergy := scalarEnergy_gauge s hs hs0 hrel P A H H' hH
  dbarEnergy := dbarEnergy_gauge s hs hs0 hrel P H H' hH

include hs hs0 hrel in
theorem paperLogDet_gauge (H' : ComplexFibreSmoothLineCoefficientMetric 𝔛')
    (hH : ∀ i z, z ∈ (𝔛.chart i).target → H.weight i z = H'.weight i z * Complex.normSq (s i z)) :
    PaperJ.paperLogDet 𝔛 P A H = PaperJ.paperLogDet 𝔛' (castPartition P) (castArea A) H' ∧
      PaperJ.paperStructureConst 𝔛 P A H =
        PaperJ.paperStructureConst 𝔛' (castPartition P) (castArea A) H' :=
  have h := spectralInvariants_of_sectionEquiv (gaugeEnergyEquiv s hs hs0 hrel P A H H' hH)
  ⟨h.2.2.2.2.1, h.2.2.2.2.2⟩

end ArithCoh.Theta.SpinRefine.Gauge

namespace ArithCoh.Theta.SpinRefine.Gauge

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛) (A : ComplexFibreSmoothAreaDensity 𝔛)

/-- **Constant scaling of the line metric** (`H = c · H'`, `c > 0`) changes no spectral
invariant of `D*D`: `log det(4Δ)` and the structure constant agree. -/
theorem paperLogDet_metric_scale (H H' : ComplexFibreSmoothLineCoefficientMetric 𝔛) {c : ℝ}
    (hc : 0 < c) (hH : ∀ i z, z ∈ (𝔛.chart i).target → H.weight i z = c * H'.weight i z) :
    PaperJ.paperLogDet 𝔛 P A H = PaperJ.paperLogDet 𝔛 P A H' ∧
      PaperJ.paperStructureConst 𝔛 P A H = PaperJ.paperStructureConst 𝔛 P A H' :=
  paperLogDet_gauge (g := 𝔛.coeff) (g_zero := 𝔛.coeff_zero) (g_an := 𝔛.coeff_analytic)
    (g_self := 𝔛.coeff_self) (g_comp := 𝔛.coeff_comp) (fun _ _ => (Real.sqrt c : ℂ))
    (fun _ => differentiableOn_const _)
    (fun _ _ _ => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hc).ne')
    (fun _ _ _ _ => mul_comm _ _) P A H H' (fun i z hz => by
      rw [hH i z hz, Complex.normSq_ofReal, Real.mul_self_sqrt hc.le, mul_comm])

end ArithCoh.Theta.SpinRefine.Gauge
