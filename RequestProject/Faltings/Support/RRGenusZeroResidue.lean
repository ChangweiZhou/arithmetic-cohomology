module

public import RequestProject.Faltings.Support.RRGenusZeroStokes
public import RequestProject.Archimedean.ComplexFibreAnalyticRRPrincipal

/-!
# The residue theorem for meromorphic one-forms on `X_σ` (genus-zero RR, step 2)

For a finite set `S` with point charts `dat` and a meromorphic one-form `η ∈ Ω(E)` with
`supp E ⊆ S`, the form `β = (1 - Σ_q χ_q) η` is a global smooth `(1,0)`-form, and
`∂̄β = -Σ_q ∂̄χ_q · η` is a sum of densities each supported in one chart. Stokes
(`rrg0_stokes`) and the single-chart collapse of partition integrals give

`rrg0_residue_theorem : Σ_{q ∈ S} ∫ ∂̄χ_q · η_{i_q} = 0`,

i.e. `Σ Res η = 0`. Consequently (`rrg0_omega_order_ne_neg_one`) no form in `Ω(-p)` has
exactly a simple pole at `p`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}


local instance rrg0ResiduePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

/-- Orders of a one-form in `Ω(E)` do not depend on the chart. -/
theorem rrg0_omega_order_chart {E : ComplexFibreAnalyticDivisor C σ}
    (η : complexFibreAnalyticOmegaSubmodule C σ hSmooth E) {i j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)}
    {q : ComplexRationalPoint C σ} (hi : q ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).source) (hj : q ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).source) :
    meromorphicOrderAt (η.val j) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j) q) = meromorphicOrderAt (η.val i) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i) q) := by
  have hzT : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j) q ∈ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i)).source := by
    refine ⟨(complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).map_source hj, ?_⟩
    change (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j) q) ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).source
    rw [(complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).left_inv hj]
    exact hi
  have htr := complexFibreRR_order_transfer (Fi := η.val i) (Fj := η.val j)
    (A := deriv ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i))) hzT
    ((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j i).deriv _ hzT)
    (complexFibreFrameTransition_deriv_ne_zero C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j i hzT)
    (fun w hw => by rw [η.property.2.2.1 j i w hw]; ring)
  have hT : ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i)) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j) q) = (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i) q := by
    change (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j) q)) = _
    rw [(complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).left_inv hj]
  rw [htr.1, hT]

section Residue

variable {S : Finset (ComplexRationalPoint C σ)} (dat : ComplexFibreRRPointCharts C σ hSmooth S)
  {E : ComplexFibreAnalyticDivisor C σ} (hS : ∀ q, E q ≠ 0 → q ∈ S)
  (η : complexFibreAnalyticOmegaSubmodule C σ hSmooth E)

/-- The cut-off form `(1 - Σ_q χ_q) η`. -/
def rrg0CutForm (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z : ℂ) : ℂ := (1 - complexFibreRRCutoffSum dat j z) * η.val j z

include hS in
theorem rrg0_omega_analyticAt {j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target)
    (hzS : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm z ∉ S) : AnalyticAt ℂ (η.val j) z :=
  η.property.1 j z hz (by
    by_contra h
    exact hzS (hS _ h))

theorem rrg0CutForm_eventually_zero {j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target)
    (hp : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm z ∈ S) : rrg0CutForm dat η j =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
  filter_upwards [complexFibreRRCutoffSum_eventually_one dat hz hp] with w hw
  rw [rrg0CutForm, hw, sub_self, zero_mul]

include hS in
theorem rrg0CutForm_contDiffOn (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) :
    ContDiffOn ℝ ∞ (rrg0CutForm dat η j) (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  by_cases hp : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm z ∈ S
  · exact contDiffAt_const.congr_of_eventuallyEq (rrg0CutForm_eventually_zero dat η hz hp)
  · have hη := (rrg0_omega_analyticAt hS η hz hp).restrictScalars (𝕜 := ℝ)
    exact (contDiffAt_const.sub (complexFibreRRCutoffSum_contDiffAt dat hz)).mul hη.contDiffAt

theorem rrg0CutForm_transition (j k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z : ℂ) (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k)).source) :
    rrg0CutForm dat η j z =
      rrg0CutForm dat η k (((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k)) z) * deriv ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k)) z := by
  rw [rrg0CutForm, rrg0CutForm, complexFibreRRCutoffSum_transition dat hz,
    η.property.2.2.1 j k z hz]
  ring

/-- The chart-`q` residue density `∂̄χ_q · η_{i_q}`. -/
def rrg0ResCoeff (a : S) (w : ℂ) : ℂ := localDbar (dat.cutoff a.val) w * η.val (dat.chart a.val) w

include hS in
theorem rrg0_omega_ball_analytic (a : S) {w : ℂ}
    (hw : w ∈ Metric.ball (dat.centre a.val) (dat.rad a.val)) (hwz : w ≠ dat.centre a.val) :
    AnalyticAt ℂ (η.val (dat.chart a.val)) w := by
  have hwt := dat.ball_sub_target a.val hw
  have hnS : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).symm w ∉ S := by
    intro hS'
    by_cases heq : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).symm w = a.val
    · apply hwz
      rw [← (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).right_inv hwt, heq]
    · exact dat.symm_ne_of_mem_ball a.property hS' (Metric.ball_subset_closedBall hw) heq rfl
  exact rrg0_omega_analyticAt hS η hwt hnS

include hS in
theorem rrg0ResCoeff_contDiff (a : S) : ContDiff ℝ ∞ (rrg0ResCoeff dat η a) :=
  complexFibreRR_cutoffProduct_contDiff (dat.cutoff a.val) (dat.cutoff_eq_one_centre a.val)
    (fun _ hw hwz => rrg0_omega_ball_analytic dat hS η a hw hwz)

theorem rrg0ResCoeff_eq_zero_of_not_mem (a : S) {w : ℂ}
    (hw : w ∉ tsupport (⇑(dat.cutoff a.val))) : rrg0ResCoeff dat η a w = 0 := by
  have h0 : localDbar (dat.cutoff a.val) w = 0 := by
    apply complexFibreRR_localDbar_eventually_zero_of_eventuallyEq
    exact notMem_tsupport_iff_eventuallyEq.mp hw
  rw [rrg0ResCoeff, h0, zero_mul]

open Classical in
/-- The residue density of `q`, transported to the chart `k` as a `(1,1)`-density. -/
def rrg0ResDens (a : S) (k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (z : ℂ) : ℂ :=
  if z ∈ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val))).source then
    (Complex.normSq (deriv ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val))) z) : ℂ) *
      rrg0ResCoeff dat η a (((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val))) z)
  else 0

theorem rrg0ResDens_self (a : S) {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).target) :
    rrg0ResDens dat η a (dat.chart a.val) z = rrg0ResCoeff dat η a z := by
  have hzT : z ∈ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val))).source :=
    ⟨hz, (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).map_target hz⟩
  rw [rrg0ResDens, if_pos hzT, complexFibreFrameTransition_deriv_self C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) _ hz]
  have hTz : ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val))) z = z :=
    (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).right_inv hz
  rw [hTz]
  simp

theorem rrg0ResDens_transport (a : S) {k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ}
    (hz : z ∈ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val))).source) :
    rrg0ResDens dat η a k z =
      (Complex.normSq (deriv ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val))) z) : ℂ) *
        rrg0ResDens dat η a (dat.chart a.val) (((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val))) z) := by
  rw [rrg0ResDens, if_pos hz]
  congr 1
  exact (rrg0ResDens_self dat η a ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).map_source hz.2)).symm

include hS in
theorem rrg0ResDens_continuousOn (a : S) (k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) :
    ContinuousOn (rrg0ResDens dat η a k) (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).target := by
  classical
  letI := complexRationalPoint_t2Space C σ
  set T := (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)) with hTdef
  intro z hz
  apply ContinuousAt.continuousWithinAt
  by_cases hzT : z ∈ T.source
  · have hT := (complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k
      (dat.chart a.val)) z hzT
    have hT' := (complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k
      (dat.chart a.val)).deriv z hzT
    have hc : ContinuousAt (fun w => (Complex.normSq (deriv T w) : ℂ) *
        rrg0ResCoeff dat η a (T w)) z :=
      (Complex.continuous_ofReal.continuousAt.comp
        (Complex.continuous_normSq.continuousAt.comp hT'.continuousAt)).mul
        ((rrg0ResCoeff_contDiff dat hS η a).continuous.continuousAt.comp hT.continuousAt)
    refine hc.congr ?_
    filter_upwards [T.open_source.mem_nhds hzT] with w hw
    rw [rrg0ResDens, if_pos hw]
  · have hs : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm z ∉ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).source := fun h => hzT ⟨hz, h⟩
    set Kc := (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).symm '' tsupport (⇑(dat.cutoff a.val))
    have hKsub : tsupport (⇑(dat.cutoff a.val)) ⊆ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).target :=
      complexFibreRRCutoff_tsupport_target dat a.val
    have hcl : IsClosed Kc :=
      ((dat.cutoff a.val).hasCompactSupport.image_of_continuousOn
        ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).continuousOn_symm.mono hKsub)).isClosed
    have hnot : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm z ∉ Kc := by
      rintro ⟨y, hy, hyz⟩
      exact hs (hyz ▸ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).map_target (hKsub hy))
    apply continuousAt_const (y := (0 : ℂ)) |>.congr
    filter_upwards [((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).continuousAt_symm hz).eventually (hcl.isOpen_compl.mem_nhds hnot)]
      with w hw
    by_cases hwT : w ∈ T.source
    · rw [rrg0ResDens, if_pos hwT, rrg0ResCoeff_eq_zero_of_not_mem dat η a, mul_zero]
      intro hm
      apply hw
      refine ⟨T w, hm, ?_⟩
      exact (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).left_inv hwT.2
    · rw [rrg0ResDens, if_neg hwT]

include hS in
/-- `∂̄` of the cut-off form is minus the sum of the residue densities. -/
theorem rrg0CutForm_localDbar {k : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} {z : ℂ} (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).target) :
    localDbar (rrg0CutForm dat η k) z = -∑ a : S, rrg0ResDens dat η a k z := by
  classical
  by_cases hp : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm z ∈ S
  · rw [complexFibreRR_localDbar_eventually_zero_of_eventuallyEq
      (rrg0CutForm_eventually_zero dat η hz hp)]
    symm
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun a _ => ?_
    by_cases hs : z ∈ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val))).source
    · rw [rrg0ResDens, if_pos hs]
      have hzero : localDbar (dat.cutoff a.val)
          (((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val))) z) = 0 := by
        change localDbar (dat.cutoff a.val) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm z)) = 0
        by_cases ha : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm z = a.val
        · rw [ha]
          exact (complexFibreRR_localDbar_eventually_zero (dat.cutoff a.val)
            (dat.cutoff_eq_one_centre a.val)).self_of_nhds
        · have hns : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm z) ∉ tsupport (⇑(dat.cutoff a.val)) := by
            intro hm
            exact complexFibreRR_not_mem_cutoffImage dat a.property hp ha
              ⟨_, hm, (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).left_inv hs.2⟩
          apply complexFibreRR_localDbar_eventually_zero_of_eventuallyEq
          exact notMem_tsupport_iff_eventuallyEq.mp hns
      rw [rrg0ResCoeff, hzero, zero_mul, mul_zero]
    · rw [rrg0ResDens, if_neg hs]
  · have hη := rrg0_omega_analyticAt hS η hz hp
    have hB : HasDerivAt (η.val k) (deriv (η.val k) z) z := hη.differentiableAt.hasDerivAt
    have hA : DifferentiableAt ℝ (fun w => 1 - complexFibreRRCutoffSum dat k w) z :=
      (contDiffAt_const.sub (complexFibreRRCutoffSum_contDiffAt dat hz)).differentiableAt
        (by simp)
    have hmul := localDbar_mul_of_hasDerivAt hA hB
    change localDbar (fun w => (1 - complexFibreRRCutoffSum dat k w) * η.val k w) z = _
    rw [hmul]
    have hdiff : ∀ a ∈ (Finset.univ : Finset S), DifferentiableAt ℝ
        (complexFibreRRTr C σ hSmooth (dat.chart a.val) (dat.cutoff a.val) k) z :=
      fun a _ => (complexFibreRRTr_contDiffAt (complexFibreRRCutoff_contDiff dat a.val)
        (dat.cutoff a.val).hasCompactSupport (complexFibreRRCutoff_tsupport_target dat a.val)
        hz).differentiableAt (by simp)
    have hA' : localDbar (fun w => 1 - complexFibreRRCutoffSum dat k w) z =
        -∑ a : S, localDbar
          (complexFibreRRTr C σ hSmooth (dat.chart a.val) (dat.cutoff a.val) k) z := by
      unfold localDbar complexFibreRRCutoffSum
      rw [fderiv_const_sub, fderiv_fun_sum hdiff, map_neg, map_sum]
    rw [hA', neg_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [complexFibreRRTr_localDbar (complexFibreRRCutoff_contDiff dat a.val)
      (dat.cutoff a.val).hasCompactSupport (complexFibreRRCutoff_tsupport_target dat a.val) hz]
    by_cases hs : (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).source
    · have hzT : z ∈ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val))).source := ⟨hz, hs⟩
      rw [if_pos hs, rrg0ResDens, if_pos hzT, η.property.2.2.1 k _ z hzT,
        Complex.normSq_eq_conj_mul_self]
      simp only [rrg0ResCoeff, Complex.star_def]
      ring
    · have hzT : z ∉ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val))).source := fun h => hs h.2
      rw [if_neg hs, rrg0ResDens, if_neg hzT, zero_mul]

include hS in
/-- **The residue theorem for meromorphic one-forms on `X_σ`.** For `η ∈ Ω(E)` with
`supp E ⊆ S`, `Σ_{q ∈ S} ∫ ∂̄χ_q · η_{i_q} = 0`. -/
theorem rrg0_residue_theorem :
    ∑ a : S, ∫ w, localDbar (dat.cutoff a.val) w * η.val (dat.chart a.val) w = 0 := by
  classical
  have hst := rrg0_stokes (C := C) (σ := σ) (hSmooth := hSmooth) (rrg0CutForm dat η)
    (rrg0CutForm_contDiffOn dat hS η) (rrg0CutForm_transition dat η)
  have hpt : ∀ k : (complexFibreCanonicalUnitPartition C σ hSmooth).frames, (fun z =>
      ((complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) k z : ℝ) : ℂ) *
        localDbar (rrg0CutForm dat η k.val) z) =
      fun z => -∑ a : S, ((complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) k z : ℝ) : ℂ) *
        rrg0ResDens dat η a k.val z := by
    intro k
    funext z
    rw [← Finset.mul_sum, ← mul_neg]
    by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k.val).target
    · rw [rrg0CutForm_localDbar dat hS η hz]
    · rw [(rrg0_chartWeight_eventually_zero k hz).self_of_nhds]
      simp
  have hint : ∀ (k : (complexFibreCanonicalUnitPartition C σ hSmooth).frames) (a : S), Integrable (fun z =>
      ((complexFibrePartitionChartWeight C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) k z : ℝ) : ℂ) *
        rrg0ResDens dat η a k.val z) :=
    fun k a => rrg0_integrable_chartWeight_mul k (rrg0ResDens_continuousOn dat hS η a k.val)
  simp_rw [hpt] at hst
  rw [Finset.sum_congr rfl fun k _ => by
      rw [integral_neg, integral_finset_sum _ fun a _ => hint k a],
    Finset.sum_neg_distrib, Finset.sum_comm, neg_eq_zero] at hst
  rw [← hst]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [complexFibreSupportedDensity_partition_integral C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (complexFibreCanonicalUnitPartition C σ hSmooth) (dat.chart a.val)
    (rrg0ResDens dat η a)
    (fun k z hz => by
      have : z ∉ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val))).source := fun h => hz h.1
      rw [rrg0ResDens, if_neg this])
    (fun k z hz hs => by
      have : z ∉ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) k).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val))).source := fun h => hs h.2
      rw [rrg0ResDens, if_neg this])
    (fun k z hz => rrg0ResDens_transport dat η a hz)
    (fun k => hint k a)]
  congr 1
  funext w
  by_cases hw : w ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).target
  · rw [rrg0ResDens_self dat η a hw, rrg0ResCoeff]
  · have hns : w ∉ tsupport (⇑(dat.cutoff a.val)) := fun h =>
      hw (complexFibreRRCutoff_tsupport_target dat a.val h)
    have hnT : w ∉ ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val)).symm.trans (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart a.val))).source :=
      fun h => hw h.1
    rw [rrg0ResDens, if_neg hnT, ← rrg0ResCoeff, rrg0ResCoeff_eq_zero_of_not_mem dat η a hns]

end Residue

/-- **No form with a single simple pole.** A one-form in `Ω(-p)` cannot have order exactly
`-1` at `p`. -/
theorem rrg0_omega_order_ne_neg_one (p : ComplexRationalPoint C σ)
    (η : complexFibreAnalyticOmegaSubmodule C σ hSmooth (-Finsupp.single p (1 : ℤ)))
    {i : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)} (hi : p ∈ (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i).source) :
    meromorphicOrderAt (η.val i) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) i) p) ≠ ((-1 : ℤ) : WithTop ℤ) := by
  classical
  intro hord
  obtain ⟨dat⟩ := complexFibreRRPointCharts_nonempty C σ hSmooth ({p} : Finset _)
  have hS : ∀ q, (-Finsupp.single p (1 : ℤ)) q ≠ 0 → q ∈ ({p} : Finset _) := by
    intro q hq
    by_contra h
    apply hq
    rw [Finset.mem_singleton] at h
    simp [Ne.symm h]
  have hres := rrg0_residue_theorem dat hS η
  have hpS : p ∈ ({p} : Finset (ComplexRationalPoint C σ)) := Finset.mem_singleton_self p
  rw [Finset.sum_eq_single ⟨p, hpS⟩ (fun a _ ha => absurd (Subtype.ext
      (Finset.mem_singleton.mp a.property)) ha) (fun h => absurd (Finset.mem_univ _) h)] at hres
  have hcen := Metric.mem_ball_self (x := dat.centre p) (dat.rad_pos p)
  have hct := dat.centre_mem_target p
  have hord' : meromorphicOrderAt (η.val (dat.chart p)) (dat.centre p) =
      ((-1 : ℤ) : WithTop ℤ) := by
    rw [ComplexFibreRRPointCharts.centre, rrg0_omega_order_chart η hi (dat.mem p), hord]
  have hm : MeromorphicAt (η.val (dat.chart p)) (dat.centre p) := by
    have hE : (-Finsupp.single p (1 : ℤ)) ((complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart p)).symm (dat.centre p)) ≠ 0 := by
      rw [ComplexFibreRRPointCharts.centre, (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) (dat.chart p)).left_inv (dat.mem p)]
      simp
    exact (η.property.2.1 _ _ hct hE).2.1
  exact complexFibreRR_integral_ne_zero_of_order_eq_neg_one (dat.cutoff p) hcen
    (dat.cutoff_eq_one_centre p)
    (fun w hw hwz => rrg0_omega_ball_analytic dat hS η ⟨p, hpS⟩ hw hwz) hm hord' hres

end ArithCoh.Archimedean
