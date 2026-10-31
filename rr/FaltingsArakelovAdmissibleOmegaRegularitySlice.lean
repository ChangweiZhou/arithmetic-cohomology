import FaltingsArakelovAdmissibleOmegaGreenLaplacian

/-! # MDR, curve part: the one-variable slices of the regular part

Fix the canonical chart `φ = z_x` at `x`, and let `K : ℂ × ℂ → ℝ` satisfy, on an open `N` inside
the chart target, `log G(φ⁻¹ z, φ⁻¹ w) = log |w - z| + K(z, w)` for `z ≠ w`. Assume only that each
slice `K(z, ·)` is continuous on `N` (no joint regularity). Then:

* `arakelovGreenSlice_diag_germ`: near `w = z`, `log G(φ⁻¹ z, φ⁻¹ w) - log |w - z|` is the smooth
  function `log |dslope T z w| - Re R_q(φ⁻¹ w)`, with `T = z_q ∘ φ⁻¹` the chart transition and
  `R_q` the smooth regular part of the HEAD Green function at `q = φ⁻¹ z`;
* `arakelovGreenSlice_contDiffAt`: every slice `K(z, ·)` is `C^∞` on `N`, including at `w = z`;
* `arakelovGreenSlice_laplacian`: `Δ_w K(z, w) = -2π A(w) / V` on `N`, including at `w = z`.

Everything here is proved; there are no hypotheses beyond the data above.
-/
noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Filter MeasureTheory Set
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Archimedean
open ArithCoh.Jorgenson.DeligneDualLine ArithCoh.Jorgenson.OmegaAdjKaehler
open scoped Topology Classical ContDiff
namespace ArithCoh.Faltings.RiemannRochConstruction

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve))

local instance arakelovOmegaSlicePointTopology :
    TopologicalSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPointTopology C.toProjectiveFlatRelativeCurve σ
local instance arakelovOmegaSlicePointMeasurableSpace :
    MeasurableSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  borel (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ)
local instance arakelovOmegaSlicePointT2 :
    T2Space (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ) :=
  complexRationalPoint_t2Space C.toProjectiveFlatRelativeCurve σ

local notation "C₀" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

variable
  (P : ComplexFibreFiniteFramePartition C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C.toProjectiveFlatRelativeCurve σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ))

local notation "GA" => complexFibreMultiplicativeGreen C.toProjectiveFlatRelativeCurve σ hSmooth P A
  hConnected
local notation "VA" => Measure.real (complexFibreGlobalAreaMeasure C.toProjectiveFlatRelativeCurve
  σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) P A) univ

/-- A local biholomorphism has nonzero derivative. -/
theorem arakelovChartTransition_deriv_ne_zero (T : OpenPartialHomeomorph ℂ ℂ) {z : ℂ}
    (hz : z ∈ T.source) (hT : AnalyticAt ℂ T z) (hT' : AnalyticAt ℂ T.symm (T z)) :
    deriv T z ≠ 0 := by
  have h1 : HasDerivAt (T.symm ∘ T) (deriv T.symm (T z) * deriv T z) z :=
    hT'.differentiableAt.hasDerivAt.comp z hT.differentiableAt.hasDerivAt
  have h2 : HasDerivAt (T.symm ∘ T) 1 z :=
    (hasDerivAt_id z).congr_of_eventuallyEq ((T.eventually_left_inverse hz).mono fun y hy => hy)
  intro h0
  have := h1.unique h2
  rw [h0, mul_zero] at this
  exact zero_ne_one this

/-- **The slice germ at the diagonal.** -/
theorem arakelovGreenSlice_diag_germ (x : Pt) {z : ℂ}
    (hz : z ∈ (arakelovOmegaChart C σ hSmooth x).target) :
    ∃ F : ℂ → ℝ, ContDiffAt ℝ ∞ F z ∧ ∀ᶠ w in 𝓝 z, w ≠ z →
      Real.log (GA ((arakelovOmegaChart C σ hSmooth x).symm z)
        ((arakelovOmegaChart C σ hSmooth x).symm w)) = Real.log ‖w - z‖ + F w := by
  let φ := arakelovOmegaChart C σ hSmooth x
  let q := φ.symm z
  let ψ := arakelovOmegaChart C σ hSmooth q
  let T := φ.symm.trans ψ
  let R := complexFibreLogRegularPart C₀ σ hSmooth P A hConnected q
  have hqψ : q ∈ ψ.source :=
    complexFibreLineFrameChart_mem_source C₀ σ hSmooth O (complexFibreCanonicalUnitFrameChart C₀ σ q)
  have hzT : z ∈ T.source := ⟨hz, hqψ⟩
  have hboth := complexFibreLineFrameChart_transition_analyticOnNhd_both C₀ σ hSmooth O
    (complexFibreCanonicalUnitFrameChart C₀ σ x) (complexFibreCanonicalUnitFrameChart C₀ σ q)
  have hTa : AnalyticAt ℂ T z := hboth.1 z hzT
  have hTi : AnalyticAt ℂ T.symm (T z) := hboth.2 (T z) (T.map_source hzT)
  have hd0 : deriv T z ≠ 0 := arakelovChartTransition_deriv_ne_zero T hzT hTa hTi
  let D := dslope T z
  have hDa : AnalyticAt ℂ D z := by
    obtain ⟨p, hp⟩ := hTa
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  have hDz : D z ≠ 0 := by
    change dslope T z z ≠ 0
    rw [dslope_same]
    exact hd0
  have hRc : ContDiffAt ℝ ∞ (fun w => R.val (φ.symm w)) z :=
    complexFibreScalarInChart_contDiffAt C₀ σ hSmooth R.val
      (complexFibreCanonicalUnitFrameChart C₀ σ x).center z R.property hz.1
  refine ⟨fun w => Real.log ‖D w‖ - (R.val (φ.symm w)).re,
    (arakelovContDiffAt_log_norm hDa hDz).sub
      ((Complex.reCLM.contDiff.contDiffAt).comp z hRc), ?_⟩
  -- the cutoff is `1` near the pole
  let Ω := complexFibreCutoffLogChartTarget C₀ σ hSmooth q
  let a := complexFibreCutoffLogChartPole C₀ σ hSmooth q
  let ha := complexFibreCutoffLogChartPole_mem C₀ σ hSmooth q
  have hχ : ∀ᶠ w in 𝓝 z, (chartLogCutoff Ω a ha : ℂ → ℂ) (T w) = 1 :=
    (hTa.continuousAt.tendsto).eventually (chartLogCutoff_eventuallyEq_one Ω a ha)
  filter_upwards [T.open_source.mem_nhds hzT, hχ] with w hwT hwχ hwz
  have hwt : w ∈ φ.target := hwT.1
  have hne : φ.symm w ≠ q := fun h => hwz (φ.symm.injOn hwt hz h)
  have hTne : T w ≠ T z := fun h => hwz (T.injOn hwT hzT h)
  have hTw : T w - T z = (w - z) * D w := by
    have := sub_smul_dslope T z w
    rw [smul_eq_mul] at this
    exact this.symm
  have hDw : D w ≠ 0 := by
    intro h0
    rw [h0, mul_zero, sub_eq_zero] at hTw
    exact hTne hTw
  have hwz' : w - z ≠ 0 := sub_ne_zero.mpr hwz
  have hcut : complexFibreGlobalCutoffNegLog C₀ σ hSmooth q (φ.symm w) =
      -((Real.log ‖T w - T z‖ : ℝ) : ℂ) := by
    rw [complexFibreGlobalCutoffNegLog_apply C₀ σ hSmooth q (φ.symm w) hwT.2,
      chartCutoffNegLogPotential]
    change -((chartLogCutoff Ω a ha : ℂ → ℂ) (T w) * chartLogNormAt a (T w)) = _
    rw [hwχ, one_mul]
    rfl
  have hNLP : complexFibreNormalizedLogPotential C₀ σ hSmooth P A hConnected q (φ.symm w) =
      complexFibreGlobalCutoffNegLog C₀ σ hSmooth q (φ.symm w) + R.val (φ.symm w) := rfl
  change Real.log (GA q (φ.symm w)) = _
  rw [complexFibreMultiplicativeGreen_apply_of_ne C₀ σ hSmooth P A hConnected q _ hne,
    Real.log_exp, hNLP, hcut, hTw, norm_mul,
    Real.log_mul (norm_ne_zero_iff.mpr hwz') (norm_ne_zero_iff.mpr hDw)]
  simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re]
  ring

/-- **Off the diagonal**, `log G(q, φ⁻¹ ·)` is smooth. -/
theorem arakelovGreenSlice_off_contDiffAt (x q : Pt) {w : ℂ}
    (hw : w ∈ (arakelovOmegaChart C σ hSmooth x).target)
    (hne : (arakelovOmegaChart C σ hSmooth x).symm w ≠ q) :
    ContDiffAt ℝ ∞ (fun η => Real.log (GA q ((arakelovOmegaChart C σ hSmooth x).symm η))) w := by
  let φ := arakelovOmegaChart C σ hSmooth x
  let i := complexFibreCanonicalUnitFrameChart C₀ σ x
  obtain ⟨t, ht⟩ := complexFibreGlobalCutoffNegLog_exists_smooth_germ C₀ σ hSmooth q (φ.symm w) hne
  let s := t + complexFibreLogRegularPart C₀ σ hSmooth P A hConnected q
  have hs : complexFibreNormalizedLogPotential C₀ σ hSmooth P A hConnected q =ᶠ[𝓝 (φ.symm w)]
      s.val := by
    filter_upwards [ht] with y' hy'
    change complexFibreGlobalCutoffNegLog C₀ σ hSmooth q y' +
      (complexFibreLogRegularPart C₀ σ hSmooth P A hConnected q).val y' =
      t.val y' + (complexFibreLogRegularPart C₀ σ hSmooth P A hConnected q).val y'
    rw [hy']
  have hsc : ContDiffAt ℝ ∞ (fun η => s.val (φ.symm η)) w :=
    complexFibreScalarInChart_contDiffAt C₀ σ hSmooth s.val i.center w s.property hw.1
  have hct : ContinuousAt φ.symm w := φ.continuousAt_symm hw
  have hev : (fun η => Real.log (GA q (φ.symm η))) =ᶠ[𝓝 w]
      fun η => -(s.val (φ.symm η)).re := by
    filter_upwards [hct.eventually_ne hne, hct.eventually hs] with η h1 h2
    rw [complexFibreMultiplicativeGreen_apply_of_ne C₀ σ hSmooth P A hConnected q _ h1,
      Real.log_exp, h2]
  exact (((Complex.reCLM.contDiff.contDiffAt).comp w hsc).neg).congr_of_eventuallyEq hev

/-- `localEuclideanLaplacian f` is continuous at a point where `f` is `C^∞`. -/
theorem arakelovLocalLaplacian_continuousAt {f : ℂ → ℂ} {z : ℂ} (hf : ContDiffAt ℝ ∞ f z) :
    ContinuousAt (localEuclideanLaplacian f) z := by
  have hf2 : ContDiffAt ℝ 2 f z := hf.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have h2 : ContDiffAt ℝ 0 (fderiv ℝ (fderiv ℝ f)) z :=
    (hf2.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by simp)
  have hc := h2.continuousAt
  show ContinuousAt (fun η => fderiv ℝ (fderiv ℝ f) η 1 1 +
    fderiv ℝ (fderiv ℝ f) η Complex.I Complex.I) z
  exact ((hc.clm_apply continuousAt_const).clm_apply continuousAt_const).add
    ((hc.clm_apply continuousAt_const).clm_apply continuousAt_const)

variable {C σ hSmooth P A hConnected}

/-- **Every slice `K(z, ·)` is smooth on `N`.** -/
theorem arakelovGreenSlice_contDiffAt {x : Pt} {N : Set ℂ} (hNo : IsOpen N)
    (hNt : N ⊆ (arakelovOmegaChart C σ hSmooth x).target) {Kf : ℂ × ℂ → ℝ}
    (hrel : ∀ z ∈ N, ∀ w ∈ N, z ≠ w →
      Real.log (GA ((arakelovOmegaChart C σ hSmooth x).symm z)
        ((arakelovOmegaChart C σ hSmooth x).symm w)) = Real.log ‖w - z‖ + Kf (z, w))
    (hcont : ∀ z ∈ N, ContinuousOn (fun w => Kf (z, w)) N)
    {z w : ℂ} (hz : z ∈ N) (hw : w ∈ N) :
    ContDiffAt ℝ ∞ (fun η => Kf (z, η)) w := by
  let φ := arakelovOmegaChart C σ hSmooth x
  by_cases hwz : w = z
  · subst hwz
    obtain ⟨F, hF, hev⟩ := arakelovGreenSlice_diag_germ C σ hSmooth P A hConnected x (hNt hw)
    have hpunct : ∀ᶠ η in 𝓝[≠] w, Kf (w, η) = F η := by
      filter_upwards [nhdsWithin_le_nhds (hNo.mem_nhds hw), nhdsWithin_le_nhds hev,
        self_mem_nhdsWithin] with η hη h1 hηw
      have h2 := hrel w hw η hη (Ne.symm hηw)
      rw [h1 hηw] at h2
      linarith
    have hval : Kf (w, w) = F w := by
      have h1 : Tendsto (fun η => Kf (w, η)) (𝓝[≠] w) (𝓝 (Kf (w, w))) :=
        ((hcont w hw).continuousAt (hNo.mem_nhds hw)).tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun η => Kf (w, η)) (𝓝[≠] w) (𝓝 (F w)) :=
        (hF.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' (hpunct.mono fun _ h => h.symm)
      exact tendsto_nhds_unique h1 h2
    refine hF.congr_of_eventuallyEq ?_
    filter_upwards [hNo.mem_nhds hw, hev] with η hη h1
    by_cases hηw : η = w
    · rw [hηw, hval]
    · have h2 := hrel w hw η hη (Ne.symm hηw)
      rw [h1 hηw] at h2
      linarith
  · have hne : φ.symm w ≠ φ.symm z := fun h => hwz (φ.symm.injOn (hNt hw) (hNt hz) h)
    have hG := arakelovGreenSlice_off_contDiffAt C σ hSmooth P A hConnected x (φ.symm z)
      (hNt hw) hne
    have hb : AnalyticAt ℂ (fun η : ℂ => η - z) w := analyticAt_id.sub analyticAt_const
    have hL := arakelovContDiffAt_log_norm hb (sub_ne_zero.mpr hwz)
    refine (hG.sub hL).congr_of_eventuallyEq ?_
    filter_upwards [hNo.mem_nhds hw, isOpen_ne.mem_nhds hwz] with η h1 h2
    have h3 := hrel z hz η h1 (Ne.symm h2)
    change Kf (z, η) = Real.log (GA (φ.symm z) (φ.symm η)) - Real.log ‖η - z‖
    linarith

/-- **`Δ_w K(z, w) = -2π A(w) / V`** on `N`, including at `w = z`. -/
theorem arakelovGreenSlice_laplacian {x : Pt} {N : Set ℂ} (hNo : IsOpen N)
    (hNt : N ⊆ (arakelovOmegaChart C σ hSmooth x).target) {Kf : ℂ × ℂ → ℝ}
    (hrel : ∀ z ∈ N, ∀ w ∈ N, z ≠ w →
      Real.log (GA ((arakelovOmegaChart C σ hSmooth x).symm z)
        ((arakelovOmegaChart C σ hSmooth x).symm w)) = Real.log ‖w - z‖ + Kf (z, w))
    (hcont : ∀ z ∈ N, ContinuousOn (fun w => Kf (z, w)) N)
    {z w : ℂ} (hz : z ∈ N) (hw : w ∈ N) :
    localEuclideanLaplacian (fun η => (Kf (z, η) : ℂ)) w =
      ((-(2 * Real.pi * A.weight (complexFibreCanonicalUnitFrameChart C₀ σ x) w / VA) : ℝ) : ℂ) := by
  let φ := arakelovOmegaChart C σ hSmooth x
  let i := complexFibreCanonicalUnitFrameChart C₀ σ x
  have hsl : ∀ w' ∈ N, ContDiffAt ℝ ∞ (fun η => (Kf (z, η) : ℂ)) w' := fun w' hw' =>
    (Complex.ofRealCLM.contDiff.contDiffAt).comp w'
      (arakelovGreenSlice_contDiffAt hNo hNt hrel hcont hz hw')
  -- off the diagonal
  have hoff : ∀ w' ∈ N, w' ≠ z → localEuclideanLaplacian (fun η => (Kf (z, η) : ℂ)) w' =
      ((-(2 * Real.pi * A.weight i w' / VA) : ℝ) : ℂ) := by
    intro w' hw' hw'z
    have hne : φ.symm w' ≠ φ.symm z := fun h => hw'z (φ.symm.injOn (hNt hw') (hNt hz) h)
    have hG := arakelovGreenLog_chart_laplacian C σ hSmooth P A hConnected x (φ.symm z)
      (hNt hw') hne
    have hHC : ContDiffAt ℝ 2 (fun η => (Kf (z, η) : ℂ)) w' :=
      (hsl w' hw').of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
    have hb : AnalyticAt ℂ (fun η : ℂ => η - z) w' := analyticAt_id.sub analyticAt_const
    have hbz : w' - z ≠ 0 := sub_ne_zero.mpr hw'z
    have hLC : ContDiffAt ℝ 2 (fun η => ((Real.log ‖η - z‖ : ℝ) : ℂ)) w' :=
      ((Complex.ofRealCLM.contDiff.contDiffAt).comp w'
        (arakelovContDiffAt_log_norm hb hbz)).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
    have hev : (fun w => ((Real.log (GA (φ.symm z) (φ.symm w)) : ℝ) : ℂ)) =ᶠ[𝓝 w']
        fun η => (Kf (z, η) : ℂ) + ((Real.log ‖η - z‖ : ℝ) : ℂ) := by
      filter_upwards [hNo.mem_nhds hw', isOpen_ne.mem_nhds hw'z] with η h1 h2
      rw [hrel z hz η h1 (Ne.symm h2)]
      push_cast
      ring
    rw [arakelovLaplacian_congr hev, arakelovLaplacian_add hHC hLC,
      arakelovLaplacian_ofReal_log_norm hb hbz, add_zero] at hG
    exact hG
  by_cases hwz : w ≠ z
  · exact hoff w hw hwz
  · push_neg at hwz
    subst hwz
    have hAc : ContinuousAt (fun η => ((-(2 * Real.pi * A.weight i η / VA) : ℝ) : ℂ)) w := by
      have hw' : ContinuousAt (A.weight i) w :=
        (A.smooth i).continuousOn.continuousAt
          ((complexFibreLineFrameChart C₀ σ hSmooth O i).open_target.mem_nhds (hNt hz))
      exact Complex.continuous_ofReal.continuousAt.comp
        (((continuousAt_const.mul hw').div_const _).neg)
    have h1 : Tendsto (localEuclideanLaplacian (fun η => (Kf (w, η) : ℂ))) (𝓝[≠] w)
        (𝓝 (localEuclideanLaplacian (fun η => (Kf (w, η) : ℂ)) w)) :=
      (arakelovLocalLaplacian_continuousAt (hsl w hz)).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (localEuclideanLaplacian (fun η => (Kf (w, η) : ℂ))) (𝓝[≠] w)
        (𝓝 (((-(2 * Real.pi * A.weight i w / VA) : ℝ) : ℂ))) := by
      refine (hAc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [nhdsWithin_le_nhds (hNo.mem_nhds hz), self_mem_nhdsWithin] with η hη hηw
      exact (hoff η hη hηw).symm
    exact tendsto_nhds_unique h1 h2

end ArithCoh.Faltings.RiemannRochConstruction
