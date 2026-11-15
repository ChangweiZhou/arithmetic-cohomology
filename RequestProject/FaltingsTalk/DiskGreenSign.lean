import RequestProject.FaltingsTalk.DiskGreenTest

/-! # Faltings talk §3, M4b: the Laplacian of the test function and atoms of `μ_A`

* `diskTest_laplacian_sign`: `LF_A f + 1/V` is real and `≥ 0` everywhere on `X_σ`
  (off `x`: `−LF_A(τ ∘ z) ≥ 0`; at `x`: by continuity, `x` not being isolated).
* `globalAreaMeasure_singleton`: `μ_A {x} = 0`.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter Metric
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Topology ContDiff Manifold ENNReal

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K]
  {C : LCIProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve)}

local notation "C0" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance diskGreenSignTopology : TopologicalSpace Pt := complexRationalPointTopology C0 σ
local instance diskGreenSignT2 : T2Space Pt := complexRationalPoint_t2Space C0 σ
local instance diskGreenSignMeasurable : MeasurableSpace Pt := borel Pt
local instance diskGreenSignBorel : BorelSpace Pt := ⟨rfl⟩

/-- The centre of an embedded disk is not isolated. -/
theorem disk_center_nhdsNE_neBot {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) :
    (𝓝[≠] x).NeBot := by
  have h0 : (0 : ℂ) ∈ ψ.chart.target := by rw [ψ.target_eq]; exact mem_ball_self one_pos
  have hx : ψ.chart.symm 0 = x := by rw [← ψ.center, ψ.chart.left_inv ψ.mem_source]
  have ht : Tendsto ψ.chart.symm (𝓝[≠] (0 : ℂ)) (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have h1 := (ψ.chart.symm.continuousAt h0).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      rwa [hx] at h1
    · filter_upwards [nhdsWithin_le_nhds (ψ.chart.open_target.mem_nhds h0), self_mem_nhdsWithin]
        with u hu hu0 h
      apply hu0
      have := ψ.chart.right_inv hu
      rw [h, ψ.center] at this
      exact this.symm
  exact ht.neBot

/-- `μ_A` has no atoms. -/
theorem globalAreaMeasure_singleton (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C0 σ hSmooth O) (x : Pt) :
    complexFibreGlobalAreaMeasure C0 σ hSmooth O P A {x} = 0 := by
  classical
  rw [← lintegral_indicator_one (measurableSet_singleton x),
    complexFibreGlobalAreaMeasure_lintegral C0 σ hSmooth O P A _
      (measurable_one.indicator (measurableSet_singleton x))]
  refine Finset.sum_eq_zero fun k _ => ?_
  set φ := complexFibreLineFrameChart C0 σ hSmooth O k.val
  refine (lintegral_congr_ae ?_).trans lintegral_zero
  refine ae_iff.mpr (measure_mono_null (fun z hz => ?_) (measure_singleton (φ x)))
  by_contra hzx
  apply hz
  by_cases ht : z ∈ φ.target
  · have : φ.symm z ≠ x := fun h => hzx (by rw [← h, φ.right_inv ht]; rfl)
    simp [indicator_of_notMem (show φ.symm z ∉ ({x} : Set Pt) from this)]
  · have h0 : complexFibrePartitionChartWeight C0 σ hSmooth O P k z = 0 := by
      unfold complexFibrePartitionChartWeight; exact if_neg ht
    simp [h0]

/-- **Sign of `LF_A f + 1/V`.** -/
theorem diskTest_laplacian_sign (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (A : ComplexFibreSmoothAreaDensity C0 σ hSmooth O) (hConnected : PreconnectedSpace Pt)
    {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) {r lam : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hlam : 0 < lam) (q : Pt) :
    ((complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth A
        (diskTestScalar P A hConnected ψ hr0 hr1 hlam)).val q +
      (((Measure.real (complexFibreGlobalAreaMeasure C0 σ hSmooth O P A) univ)⁻¹ : ℝ) : ℂ)).im = 0 ∧
    0 ≤ ((complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth A
        (diskTestScalar P A hConnected ψ hr0 hr1 hlam)).val q +
      (((Measure.real (complexFibreGlobalAreaMeasure C0 σ hSmooth O P A) univ)⁻¹ : ℝ) : ℂ)).re := by
  classical
  set F := diskTestScalar P A hConnected ψ hr0 hr1 hlam
  set LF := complexFibreSmoothScalarFaltingsLaplacian C0 σ hSmooth A
  set v : ℂ := (((Measure.real (complexFibreGlobalAreaMeasure C0 σ hSmooth O P A) univ)⁻¹ : ℝ) : ℂ)
  set S : Set ℂ := {w | w.im = 0 ∧ 0 ≤ w.re}
  suffices h : ∀ q, q ≠ x → (LF F).val q + v ∈ S by
    by_cases hqx : q = x
    · subst hqx
      haveI := disk_center_nhdsNE_neBot ψ
      have hS : IsClosed S := (isClosed_eq Complex.continuous_im continuous_const).inter
        (isClosed_le continuous_const Complex.continuous_re)
      have hc : Continuous fun q => (LF F).val q + v :=
        (complexFibreSmoothScalar_continuous C0 σ hSmooth _).add continuous_const
      have hcl := (hS.preimage hc).closure_subset_iff.mpr (fun y hy => h y hy)
      exact hcl (mem_closure_iff_nhdsWithin_neBot.mpr ‹_›)
    · exact h q hqx
  intro q hqx
  obtain ⟨su, hsu⟩ := complexFibreNormalizedLogPotential_exists_smooth_germ C0 σ hSmooth P A
    hConnected x q hqx
  have hLu := complexFibreNormalizedLogPotential_smooth_germ_laplacian C0 σ hSmooth A P
    hConnected x q hqx su hsu
  set st := su - F
  have hsplit : (LF su).val q = (LF st).val q + (LF F).val q := by
    rw [show su = st + F from (sub_add_cancel su F).symm]
    simp only [LF, complexFibreSmoothScalarFaltingsLaplacian_add]
    rfl
  have hst : st.val =ᶠ[𝓝 q] fun y => (diskTau ψ r lam y : ℂ) := by
    filter_upwards [hsu, isOpen_compl_singleton.mem_nhds hqx] with y hy hyx
    have hyx' : y ≠ x := hyx
    change su.val y - diskTestFun P A hConnected ψ r lam y = _
    simp only [diskTestFun, if_neg hyx', ← hy]
    ring
  have hw : (LF F).val q + v = -(LF st).val q := by
    rw [hsplit] at hLu
    linear_combination hLu
  rw [hw]
  by_cases hqs : q ∈ ψ.chart.source
  · have hst' : st.val =ᶠ[𝓝 q] fun y => (rotProfile r lam (ψ.chart y) : ℂ) := by
      filter_upwards [hst, ψ.chart.open_source.mem_nhds hqs] with y hy hys
      rw [hy]; simp only [diskTau, if_pos hys]
    obtain ⟨him, hre⟩ := faltingsLaplacian_rotProfile A ψ hlam st hqs
      (disk_chart_ne_zero ψ hqs hqx) hst'
    exact ⟨by rw [Complex.neg_im, him, neg_zero], by rw [Complex.neg_re]; linarith⟩
  · have h0 : st.val =ᶠ[𝓝 q] (complexFibreSmoothScalarConstant C0 σ hSmooth 0).val := by
      filter_upwards [hst, diskTau_eventually_zero ψ hr0 hr1 hlam hqs] with y hy hy0
      rw [hy, hy0.1]; simp [complexFibreSmoothScalarConstant]
    rw [complexFibreSmoothScalarFaltingsLaplacian_congr_germ C0 σ hSmooth A st _ q h0,
      complexFibreSmoothScalarFaltingsLaplacian_constant]
    simp [S]

end ArithCoh.FaltingsTalk
