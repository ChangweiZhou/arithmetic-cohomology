import RequestProject.FaltingsTalk.DiskChartForm
import RequestProject.FaltingsTalk.DiskRadialProfile

/-! # Faltings talk §3, M4b: smoothness and the Faltings Laplacian in a disk coordinate

* `contMDiffAt_of_inChart`, `contMDiffAt_comp_disk`, `contMDiffAt_comp_globalChart`: a function on
  `X_σ` that is locally `h ∘ z` (`z` the disk coordinate or a global chart) with `h` smooth is
  smooth for the repo's manifold structure.
* `faltingsLaplacian_rotProfile`: if a smooth `s` agrees near `p` (with `z(p) ≠ 0`) with the radial
  profile `τ ∘ z`, then `LF_A s (p)` is real and `≤ 0` (subharmonicity of `τ` transported along the
  holomorphic transition by `hessTrace_comp_holomorphic`; the coefficient is `−(2πA)⁻¹`).
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter Metric
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Topology ContDiff Manifold

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K]
  {C : LCIProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve)}

local notation "C0" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Gc" => complexFibreGlobalChartAt C.toProjectiveFlatRelativeCurve σ hSmooth

local instance diskChartSmoothTopology : TopologicalSpace Pt := complexRationalPointTopology C0 σ

theorem globalChart_mem_source (p : Pt) : p ∈ (Gc p).source :=
  complexFibreGlobalChartAt_mem_source C0 σ hSmooth p

theorem frameChart_mem_source (p : Pt) :
    p ∈ (complexFibreLineFrameChart C0 σ hSmooth O (complexFibreCanonicalUnitFrameChart C0 σ p)).source :=
  complexFibreLineFrameChart_mem_source C0 σ hSmooth O (complexFibreCanonicalUnitFrameChart C0 σ p)

/-- Smoothness from the representative in the global chart at the point. -/
theorem contMDiffAt_of_inChart (F : Pt → ℂ) {p : Pt}
    (h : ContDiffAt ℝ ∞ (F ∘ (Gc p).symm) ((Gc p) p)) :
    letI := complexFibreChartedSpace C0 σ hSmooth
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F p := by
  letI := complexFibreChartedSpace C0 σ hSmooth
  have hp := globalChart_mem_source (hSmooth := hSmooth) p
  have hcont : ContinuousAt F p := by
    have h1 := h.continuousAt.comp ((Gc p).continuousAt hp)
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [(Gc p).open_source.mem_nhds hp] with q hq
    simp only [Function.comp_apply, (Gc p).left_inv hq]
  refine (contMDiffAt_iff (I := modelWithCornersSelf ℝ ℂ)
    (I' := modelWithCornersSelf ℝ ℂ)).mpr ⟨hcont, ?_⟩
  change ContDiffWithinAt ℝ ∞ (F ∘ (Gc p).symm) (Set.range (id : ℂ → ℂ)) ((Gc p) p)
  rw [Set.range_id]
  exact h.contDiffWithinAt

/-- The disk coordinate read in the global chart at `p ∈ source` is holomorphic. -/
theorem disk_globalChart_analyticAt {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) {p : Pt}
    (hp : p ∈ ψ.chart.source) :
    AnalyticAt ℂ (ψ.chart ∘ (Gc p).symm) ((Gc p) p) := by
  set j := complexFibreCanonicalUnitFrameChart C0 σ p
  have hf := frameChart_mem_source (hSmooth := hSmooth) p
  have hmem : (complexFibreLineFrameChart C0 σ hSmooth O j) p ∈
      ((complexFibreLineFrameChart C0 σ hSmooth O j).symm.trans ψ.chart).source := by
    refine ⟨(complexFibreLineFrameChart C0 σ hSmooth O j).map_source hf, ?_⟩
    change (complexFibreLineFrameChart C0 σ hSmooth O j).symm
      ((complexFibreLineFrameChart C0 σ hSmooth O j) p) ∈ ψ.chart.source
    rw [(complexFibreLineFrameChart C0 σ hSmooth O j).left_inv hf]
    exact hp
  exact ψ.holo_from j _ hmem

theorem contMDiffAt_comp_disk {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (F : Pt → ℂ)
    (h : ℂ → ℂ) {p : Pt} (hp : p ∈ ψ.chart.source) (hh : ContDiffAt ℝ ∞ h (ψ.chart p))
    (hF : F =ᶠ[𝓝 p] h ∘ ψ.chart) :
    letI := complexFibreChartedSpace C0 σ hSmooth
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F p := by
  have hpG := globalChart_mem_source (hSmooth := hSmooth) p
  apply contMDiffAt_of_inChart
  have ha : ContDiffAt ℝ ∞ (ψ.chart ∘ (Gc p).symm) ((Gc p) p) :=
    ((disk_globalChart_analyticAt ψ hp).contDiffAt (n := ∞)).restrict_scalars ℝ
  have hh' : ContDiffAt ℝ ∞ h ((ψ.chart ∘ (Gc p).symm) ((Gc p) p)) := by
    simpa only [Function.comp_apply, (Gc p).left_inv hpG] using hh
  refine (hh'.comp _ ha).congr_of_eventuallyEq ?_
  have ht : Tendsto (Gc p).symm (𝓝 ((Gc p) p)) (𝓝 p) := by
    simpa only [(Gc p).left_inv hpG] using ((Gc p).symm.continuousAt ((Gc p).map_source hpG)).tendsto
  filter_upwards [ht.eventually hF] with z hz
  exact hz

theorem contMDiffAt_comp_globalChart (F : Pt → ℂ) (h : ℂ → ℂ) {p : Pt}
    (hh : ContDiffAt ℝ ∞ h ((Gc p) p)) (hF : F =ᶠ[𝓝 p] h ∘ (Gc p)) :
    letI := complexFibreChartedSpace C0 σ hSmooth
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ F p := by
  have hpG := globalChart_mem_source (hSmooth := hSmooth) p
  apply contMDiffAt_of_inChart
  refine hh.congr_of_eventuallyEq ?_
  have ht : Tendsto (Gc p).symm (𝓝 ((Gc p) p)) (𝓝 p) := by
    simpa only [(Gc p).left_inv hpG] using ((Gc p).symm.continuousAt ((Gc p).map_source hpG)).tendsto
  filter_upwards [ht.eventually hF, (Gc p).open_target.mem_nhds ((Gc p).map_source hpG)] with z hz hzt
  simp only [Function.comp_apply] at hz ⊢
  rw [hz, (Gc p).right_inv hzt]

/-- **Sign of the Faltings Laplacian on the radial profile**: `LF_A s (p)` is real and `≤ 0`. -/
theorem faltingsLaplacian_rotProfile (A : ComplexFibreSmoothAreaDensity C0 σ hSmooth O)
    {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) {r lam : ℝ} (hlam : 0 < lam)
    (s : complexFibreSmoothScalarSubmodule C0 σ hSmooth) {p : Pt} (hp : p ∈ ψ.chart.source)
    (hp0 : ψ.chart p ≠ 0)
    (hs : s.val =ᶠ[𝓝 p] fun q => (rotProfile r lam (ψ.chart q) : ℂ)) :
    ((complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth A s).val p).im = 0 ∧
      ((complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth A s).val p).re ≤ 0 := by
  set i := complexFibreCanonicalUnitFrameChart C0 σ p
  have hpG := globalChart_mem_source (hSmooth := hSmooth) p
  set z := (Gc p) p
  have hz : z ∈ (complexFibreLineFrameChart C0 σ hSmooth O i).target :=
    (complexFibreLineFrameChart C0 σ hSmooth O i).map_source (frameChart_mem_source p)
  have hLF := complexFibreSmoothScalarFaltingsLaplacian_in_chart C0 σ hSmooth A s i z hz
  have hleft : complexFibreScalarInChart C0 σ hSmooth
      (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth A s).val i.center z =
      (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth A s).val p := by
    change (complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth A s).val ((Gc p).symm z) = _
    rw [(Gc p).left_inv hpG]
  rw [hleft] at hLF
  obtain ⟨G, hG, hτ⟩ := rotProfile_eq_comp (r := r) (lam := lam) hp0
  set T := ψ.chart ∘ (Gc p).symm
  have hT : AnalyticAt ℂ T z := disk_globalChart_analyticAt ψ hp
  have hTz : T z = ψ.chart p := by simp only [T, Function.comp_apply, z, (Gc p).left_inv hpG]
  have hGT : AnalyticAt ℂ (G ∘ T) z := by
    refine AnalyticAt.comp ?_ hT
    rw [hTz]; exact hG
  have hev : complexFibreScalarInChart C0 σ hSmooth s.val i.center =ᶠ[𝓝 z]
      rotPhiC lam ∘ (G ∘ T) := by
    have ht : Tendsto (Gc p).symm (𝓝 z) (𝓝 p) := by
      simpa only [z, (Gc p).left_inv hpG] using
        ((Gc p).symm.continuousAt ((Gc p).map_source hpG)).tendsto
    filter_upwards [ht.eventually hs] with w hw
    change s.val ((Gc p).symm w) = _
    rw [hw]
    exact congrFun hτ (ψ.chart ((Gc p).symm w))
  have hc2 : ContDiffAt ℝ 2 (rotPhiC lam) ((G ∘ T) z) :=
    (Complex.ofRealCLM.contDiff.comp ((contDiff_infty.mp (rotPhi_contDiff lam) 2).comp
      Complex.reCLM.contDiff)).contDiffAt
  have hΔ : localEuclideanLaplacian (complexFibreScalarInChart C0 σ hSmooth s.val i.center) z =
      (‖deriv (G ∘ T) z‖ ^ 2) • localEuclideanLaplacian (rotPhiC lam) ((G ∘ T) z) := by
    rw [chartClassical_laplacian_congr hev]
    exact ArithCoh.Analysis.hessTrace_comp_holomorphic hGT hc2
  obtain ⟨hval, hnn⟩ := rotPhiC_laplacian hlam ((G ∘ T) z)
  rw [hΔ, hval] at hLF
  have hA : 0 < A.weight i z := A.positive i z hz
  set d := deriv (fun y => Real.smoothTransition (y / lam)) ((G ∘ T) z).re
  set m := ‖deriv (G ∘ T) z‖ ^ 2
  have hrhs : -(2 * (Real.pi : ℂ) * (A.weight i z : ℂ))⁻¹ * (m • (d : ℂ)) =
      ((-(2 * Real.pi * A.weight i z)⁻¹ * (m * d) : ℝ) : ℂ) := by
    rw [Complex.real_smul]; push_cast; ring
  rw [hLF, hrhs, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_⟩
  have : 0 ≤ (2 * Real.pi * A.weight i z)⁻¹ * (m * d) :=
    mul_nonneg (inv_nonneg.mpr (by positivity)) (mul_nonneg (sq_nonneg _) hnn)
  linarith

end ArithCoh.FaltingsTalk
