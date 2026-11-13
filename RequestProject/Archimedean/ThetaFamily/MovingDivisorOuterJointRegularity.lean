import RequestProject.Archimedean.ThetaFamily.MovingDivisorJointRegularity
import RequestProject.Archimedean.ThetaFamily.MovingDivisorOuterSection

/-!
# Joint regularity of the actual glued outer logarithmic section

The coefficient below is literal evaluation of `movingDivisorOuterSection`
in the original canonical unit frame, for every original chart center.
Its domain is the fixed physical outer open times the fixed parameter disk.
The auxiliary total function is assigned zero outside that product domain;
no boundary regularity of this auxiliary extension is asserted.

On the chosen-chart part, the actual section is the already constructed
outer potential after the original analytic coordinate transition. On the
complement of the cutoff's physical compact support it is uniformly zero.
These two open local descriptions prove joint smoothness and parameter
holomorphy without an annular compact-support assertion or a new gluing API.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField Set Metric Filter TopologicalSpace
open ArithCoh.Curves
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.ThetaFamily

open ChosenChartProduct

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
  (p : ComplexRationalPoint C σ)

local instance outerJointPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "i" => complexFibreCanonicalUnitFrameChart C σ p
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O

variable (r : ℝ) (hr : 0 < r)
  (hsub : ball (0 : ℂ) r ⊆ (complexFibreChosenChart C σ hSmooth p).chart.target)

local notation "U" => movingDivisorOuterOpen C σ hSmooth p r hr hsub
local notation "ψ" => complexFibreOpenLineFrameChart C σ hSmooth O U

/-- The actual glued section in an original canonical-unit coordinate chart.
Only the fixed receiving product domain is used for regularity below. -/
def movingDivisorOuterUnitCoefficient (b : ComplexRationalPoint C σ)
    (w : ℂ × ℂ) : ℂ := by
  classical
  let j := complexFibreCanonicalUnitFrameChart C σ b
  exact if h : ‖w.1‖ < r / 4 ∧ w.2 ∈ (ψ j).target then
    (movingDivisorOuterSection C σ hSmooth p r hr hsub w.1 h.1).val j ⟨w.2, h.2⟩
  else 0

/-- Every fixed-parameter slice is literally the previously glued section,
evaluated in the same original canonical unit frame. -/
theorem movingDivisorOuterUnitCoefficient_slice
    (b : ComplexRationalPoint C σ) (q : ℂ) (hq : ‖q‖ < r / 4)
    (z : {z : ℂ // z ∈ (ψ (complexFibreCanonicalUnitFrameChart C σ b)).target}) :
    movingDivisorOuterUnitCoefficient C σ hSmooth p r hr hsub b (q, z.val) =
      (movingDivisorOuterSection C σ hSmooth p r hr hsub q hq).val
        (complexFibreCanonicalUnitFrameChart C σ b) z := by
  have h : ‖q‖ < r / 4 ∧
      z.val ∈ (ψ (complexFibreCanonicalUnitFrameChart C σ b)).target := ⟨hq, z.property⟩
  simp only [movingDivisorOuterUnitCoefficient, dif_pos h]

/-- Both receiving frames are the same original canonical algebraic unit,
so the local formula contains only the genuine coordinate transition. -/
theorem movingDivisorOuterUnitCoefficient_apply_of_mem
    (b : ComplexRationalPoint C σ) (q : ℂ) (hq : ‖q‖ < r / 4)
    (z : ℂ) (hz : z ∈ (ψ (complexFibreCanonicalUnitFrameChart C σ b)).target)
    (hp : (φ (complexFibreCanonicalUnitFrameChart C σ b)).symm z ∈ (φ i).source) :
    movingDivisorOuterUnitCoefficient C σ hSmooth p r hr hsub b (q, z) =
      movingDivisorOuterPotential r hr q
        ((φ i) ((φ (complexFibreCanonicalUnitFrameChart C σ b)).symm z)) := by
  let j := complexFibreCanonicalUnitFrameChart C σ b
  rw [movingDivisorOuterUnitCoefficient_slice C σ hSmooth p r hr hsub b q hq ⟨z, hz⟩,
    movingDivisorOuterSection_apply_of_mem C σ hSmooth p r hr hsub q hq j ⟨z, hz⟩ hp]
  have hc : complexFibreLineFrameCoefficient C σ hSmooth O j i z = 1 := by
    rw [complexFibreLineFrameCoefficient_eq_at C σ hSmooth O j i z ⟨hz.1, hp⟩]
    exact complexLineTransitionAt_self C σ (complexFibreCanonicalUnitFrame C σ)
      ((φ j).symm z) hz.1.2
  rw [hc, one_mul]

/-- The exact glued section vanishes off the same physical compact set for
every allowed parameter. This is not a support claim inside the annulus. -/
theorem movingDivisorOuterUnitCoefficient_zero_off_compact
    (b : ComplexRationalPoint C σ) (q : ℂ) (hq : ‖q‖ < r / 4)
    (z : ℂ) (hz : z ∈ (ψ (complexFibreCanonicalUnitFrameChart C σ b)).target)
    (hp : (φ (complexFibreCanonicalUnitFrameChart C σ b)).symm z ∉
      complexFibreGlobalChartTestCompact C σ hSmooth O i
        (movingDivisorChartCutoff C σ hSmooth p r hr hsub)) :
    movingDivisorOuterUnitCoefficient C σ hSmooth p r hr hsub b (q, z) = 0 := by
  rw [movingDivisorOuterUnitCoefficient_slice C σ hSmooth p r hr hsub b q hq ⟨z, hz⟩]
  exact movingDivisorOuterSection_zero_off_compact C σ hSmooth p r hr hsub q hq
    (complexFibreCanonicalUnitFrameChart C σ b) ⟨z, hz⟩ hp

/-- Joint smoothness on every original canonical-unit chart of the fixed
physical outer open, including the region outside the chosen chart. -/
theorem movingDivisorOuterUnitCoefficient_contDiffOn_joint
    (b : ComplexRationalPoint C σ) :
    ContDiffOn ℝ ∞ (movingDivisorOuterUnitCoefficient C σ hSmooth p r hr hsub b)
      (ball (0 : ℂ) (r / 4) ×ˢ
        (ψ (complexFibreCanonicalUnitFrameChart C σ b)).target) := by
  let j := complexFibreCanonicalUnitFrameChart C σ b
  rintro ⟨q, z⟩ ⟨hq, hz⟩
  have hdom : ∀ᶠ w : ℂ × ℂ in 𝓝 (q, z),
      w.1 ∈ ball (0 : ℂ) (r / 4) ∧ w.2 ∈ (ψ j).target :=
    (isOpen_ball.prod (ψ j).open_target).mem_nhds ⟨hq, hz⟩
  by_cases hp : (φ j).symm z ∈ (φ i).source
  · let T := (φ j).symm.trans (φ i)
    have ht : z ∈ T.source := ⟨hz.1, hp⟩
    have htz : T z ∈ (φ i).target := (φ i).map_source hp
    have hout : (φ i).symm (T z) ∈ U := by
      change (φ i).symm ((φ i) ((φ j).symm z)) ∈ U
      rw [(φ i).left_inv hp]
      exact hz.2
    have hlower : r / 2 < ‖T z‖ :=
      (movingDivisorOuterOpen_mem_symm_iff C σ hSmooth p r hr hsub htz).mp hout
    have hT : ContDiffAt ℝ ∞ T z :=
      ((complexFibreLineFrameChart_transition_analyticOnNhd C σ hSmooth O j i z ht).contDiffAt (n := ∞)).restrict_scalars ℝ
    have hmap : ContDiffAt ℝ ∞ (fun w : ℂ × ℂ => (w.1, T w.2)) (q, z) :=
      contDiffAt_fst.prodMk (hT.comp (q, z) contDiffAt_snd)
    have hpot : ContDiffAt ℝ ∞
        (fun w : ℂ × ℂ => movingDivisorOuterPotential r hr w.1 w.2) (q, T z) :=
      (movingDivisorOuterPotential_contDiffOn_joint C σ hSmooth p r hr hsub).contDiffAt
        ((isOpen_ball.prod (isOpen_lt continuous_const continuous_norm)).mem_nhds
          ⟨hq, hlower⟩)
    have he : movingDivisorOuterUnitCoefficient C σ hSmooth p r hr hsub b
        =ᶠ[𝓝 (q, z)] (fun w : ℂ × ℂ => movingDivisorOuterPotential r hr w.1 (T w.2)) := by
      filter_upwards [hdom,
        (continuous_snd.tendsto (q, z)).eventually (T.open_source.mem_nhds ht)] with w hw htw
      exact movingDivisorOuterUnitCoefficient_apply_of_mem C σ hSmooth p r hr hsub b
        w.1 (by simpa only [mem_ball, dist_zero_right] using hw.1) w.2 hw.2 htw.2
    exact ((hpot.comp (q, z) hmap).congr_of_eventuallyEq he).contDiffWithinAt
  · letI := complexRationalPoint_t2Space C σ
    have hnot : (φ j).symm z ∉ complexFibreGlobalChartTestCompact C σ hSmooth O i
        (movingDivisorChartCutoff C σ hSmooth p r hr hsub) := by
      intro hc
      exact hp (complexFibreGlobalChartTestCompact_subset C σ hSmooth O i
        (movingDivisorChartCutoff C σ hSmooth p r hr hsub) hc)
    have hn : ∀ᶠ x in 𝓝 ((φ j).symm z),
        x ∉ complexFibreGlobalChartTestCompact C σ hSmooth O i
          (movingDivisorChartCutoff C σ hSmooth p r hr hsub) :=
      (complexFibreGlobalChartTestCompact_isCompact C σ hSmooth O i
        (movingDivisorChartCutoff C σ hSmooth p r hr hsub)).isClosed.isOpen_compl.mem_nhds hnot
    have hznot := ((φ j).continuousAt_symm hz.1).eventually hn
    have he : movingDivisorOuterUnitCoefficient C σ hSmooth p r hr hsub b
        =ᶠ[𝓝 (q, z)] (fun _ => 0) := by
      filter_upwards [hdom, (continuous_snd.tendsto (q, z)).eventually hznot] with w hw hnw
      exact movingDivisorOuterUnitCoefficient_zero_off_compact C σ hSmooth p r hr hsub b
        w.1 (by simpa only [mem_ball, dist_zero_right] using hw.1) w.2 hw.2 hnw
    exact (contDiffAt_const.congr_of_eventuallyEq he).contDiffWithinAt

/-- At every fixed physical outer point the same actual coefficient is
holomorphic on the full small parameter disk. -/
theorem movingDivisorOuterUnitCoefficient_analyticOnNhd_parameter
    (b : ComplexRationalPoint C σ) (z : ℂ)
    (hz : z ∈ (ψ (complexFibreCanonicalUnitFrameChart C σ b)).target) :
    AnalyticOnNhd ℂ
      (fun q => movingDivisorOuterUnitCoefficient C σ hSmooth p r hr hsub b (q, z))
      (ball (0 : ℂ) (r / 4)) := by
  let j := complexFibreCanonicalUnitFrameChart C σ b
  intro q hq
  by_cases hp : (φ j).symm z ∈ (φ i).source
  · have htz : (φ i) ((φ j).symm z) ∈ (φ i).target := (φ i).map_source hp
    have hout : (φ i).symm ((φ i) ((φ j).symm z)) ∈ U := by
      rw [(φ i).left_inv hp]
      exact hz.2
    have hlower : r / 2 < ‖(φ i) ((φ j).symm z)‖ :=
      (movingDivisorOuterOpen_mem_symm_iff C σ hSmooth p r hr hsub htz).mp hout
    have he : (fun a => movingDivisorOuterUnitCoefficient C σ hSmooth p r hr hsub b (a, z))
        =ᶠ[𝓝 q] (fun a => movingDivisorOuterPotential r hr a ((φ i) ((φ j).symm z))) := by
      filter_upwards [isOpen_ball.mem_nhds hq] with a ha
      exact movingDivisorOuterUnitCoefficient_apply_of_mem C σ hSmooth p r hr hsub b
        a (by simpa only [mem_ball, dist_zero_right] using ha) z hz hp
    exact (movingDivisorOuterPotential_analyticOnNhd_parameter C σ hSmooth p r hr hsub
      hlower q hq).congr he.symm
  · have hnot : (φ j).symm z ∉ complexFibreGlobalChartTestCompact C σ hSmooth O i
        (movingDivisorChartCutoff C σ hSmooth p r hr hsub) := by
      intro hc
      exact hp (complexFibreGlobalChartTestCompact_subset C σ hSmooth O i
        (movingDivisorChartCutoff C σ hSmooth p r hr hsub) hc)
    have he : (fun a => movingDivisorOuterUnitCoefficient C σ hSmooth p r hr hsub b (a, z))
        =ᶠ[𝓝 q] (fun _ => 0) := by
      filter_upwards [isOpen_ball.mem_nhds hq] with a ha
      exact movingDivisorOuterUnitCoefficient_zero_off_compact C σ hSmooth p r hr hsub b
        a (by simpa only [mem_ball, dist_zero_right] using ha) z hz hnot
    exact analyticAt_const.congr he.symm

end ArithCoh.Archimedean.ThetaFamily
