module

public import RequestProject.Archimedean.ComplexFibreAnalyticRRPrincipalKer

/-!
# Higher-order Mittag-Leffler on `X_σ`

For an effective divisor `D` with point charts and tail coefficients `c ∈ ker Ob`
(`Ob(c)(θ) = Σ_a ∫ ∂̄χ_a · tail_a(c) · θ = 0` for all holomorphic one-forms `θ`), the
Dolbeault solvability of `ComplexFibreAnalyticRRDolbeault` gives a global smooth section `s`
with `∂̄ s = Σ_a ∂̄χ_a · u · tail_a(c)`, and

`complexFibreRRMLFunction c = Σ_a χ_a · tail_a(c) - s / u ∈ L(D)`

has principal parts `tail_a(c)`: `complexFibreRRPrincipalMap_mlFunction : Φ(f_c) = M c`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)}

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "I" => ComplexFibreLineFrameChartIndex C σ O
local notation "φ" => complexFibreLineFrameChart C σ hSmooth O
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth
local notation "u" => complexFibreCanonicalUnitCoefficient C σ hSmooth

local instance analyticRRConstructPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

theorem complexFibreRR_originalFormCoefficient_sum {ι : Type} (s : Finset ι)
    (α : ι → complexFibreOpenSmoothLineOneSubmodule C σ hSmooth O ⊤) (j : I) (z : ℂ) :
    complexFibreOriginalFormCoefficient C σ hSmooth O (∑ a ∈ s, α a) j z =
      ∑ a ∈ s, complexFibreOriginalFormCoefficient C σ hSmooth O (α a) j z := by
  classical
  by_cases hz : z ∈ (φ j).target
  · simp only [complexFibreOriginalFormCoefficient, dif_pos hz]
    rw [Submodule.coe_sum, Finset.sum_apply, Finset.sum_apply, ContinuousLinearMap.sum_apply]
  · simp only [complexFibreOriginalFormCoefficient, dif_neg hz, Finset.sum_const_zero]

variable {D : ComplexFibreAnalyticDivisor C σ}
  (dat : ComplexFibreRRPointCharts C σ hSmooth D.support) (c : ComplexFibreRRIndex D → ℂ)

/-- The chart function `χ_a · tail_a(c)`. -/
def complexFibreRRCutTail (a : D.support) : ℂ → ℂ :=
  fun w => dat.cutoff a.val w * complexFibreRRTailAt dat c a w

theorem complexFibreRRCutTail_tsupport (a : D.support) :
    tsupport (complexFibreRRCutTail dat c a) ⊆ (φ (dat.chart a.val)).target :=
  ((tsupport_mul_subset_left (f := ⇑(dat.cutoff a.val))).trans (dat.cutoff_tsupport a.val)).trans
    (dat.ball_sub_target a.val)

theorem complexFibreRRCutTail_hasCompactSupport (a : D.support) :
    HasCompactSupport (complexFibreRRCutTail dat c a) :=
  (dat.cutoff a.val).hasCompactSupport.mul_right

theorem complexFibreRRCutTail_contDiffAt (a : D.support) {y : ℂ} (hy : y ≠ dat.centre a.val) :
    ContDiffAt ℝ ∞ (complexFibreRRCutTail dat c a) y :=
  (dat.cutoff a.val).contDiff.contDiffAt.mul
    ((complexFibreRRTailAt_analyticAt dat c a hy).restrictScalars (𝕜 := ℝ)).contDiffAt

theorem complexFibreRRCutTail_localDbar (a : D.support) {y : ℂ} (hy : y ≠ dat.centre a.val) :
    localDbar (complexFibreRRCutTail dat c a) y =
      localDbar (dat.cutoff a.val) y * complexFibreRRTailAt dat c a y :=
  localDbar_mul_of_hasDerivAt (((dat.cutoff a.val).contDiff.differentiable (by simp)) y)
    (complexFibreRRTailAt_analyticAt dat c a hy).differentiableAt.hasDerivAt

/-- The tail chart forms `∂̄χ_a · u · tail_a(c)`. -/
def complexFibreRRTailForms : ComplexFibreRRChartForms C σ hSmooth D.support where
  chart a := dat.chart a.val
  coeff a := fun w => localDbar (dat.cutoff a.val) w *
    (u (dat.chart a.val) w * complexFibreRRTailAt dat c a w)
  smooth a := complexFibreRR_cutoffProduct_contDiff (dat.cutoff a.val)
    (dat.cutoff_eq_one_centre a.val) (fun w hw hwz =>
      (complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth _ w
        (dat.ball_sub_target a.val hw)).mul (complexFibreRRTailAt_analyticAt dat c a hwz))
  compact a := complexFibreRR_cutoffProduct_hasCompactSupport (dat.cutoff a.val) _
  supp a := (complexFibreRR_cutoffProduct_tsupport (dat.cutoff a.val) _).trans
    (dat.ball_sub_target a.val)

theorem complexFibreRRTailForms_pairing
    (t : ComplexFibreComplementaryHolomorphicSections C σ hSmooth O) :
    (complexFibreRRTailForms dat c).pairing t =
      complexFibreRRObstruction dat c (complexFibreComplementaryUnitCorrectionEquiv C σ hSmooth t) := by
  rw [ComplexFibreRRChartForms.pairing, complexFibreRRObstruction_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  congr 1
  funext w
  change t.val (dat.chart a.val) w * (localDbar (dat.cutoff a.val) w *
      (u (dat.chart a.val) w * complexFibreRRTailAt dat c a w)) =
    localDbar (dat.cutoff a.val) w * (complexFibreRRTailAt dat c a w *
      (u (dat.chart a.val) w * t.val (dat.chart a.val) w))
  ring

variable (hc : c ∈ LinearMap.ker (complexFibreRRObstruction dat))
include hc

theorem complexFibreRRTailForms_exists_primitive :
    ∃ s : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤,
      complexFibreOpenLineDbar C σ hSmooth O ⊤ s = (complexFibreRRTailForms dat c).form :=
  complexFibreRR_exists_dbar_primitive_sum _ fun t => by
    rw [complexFibreRRTailForms_pairing, LinearMap.mem_ker.mp hc, LinearMap.zero_apply]

/-- The chosen Dolbeault primitive. -/
def complexFibreRRTailPrimitive : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth O ⊤ :=
  (complexFibreRRTailForms_exists_primitive dat c hc).choose

/-- Its original coefficient. -/
abbrev complexFibreRRsc (j : I) : ℂ → ℂ :=
  complexFibreOriginalLineCoefficient C σ hSmooth O (complexFibreRRTailPrimitive dat c hc) j

theorem complexFibreRRsc_localDbar {j : I} {z : ℂ} (hz : z ∈ (φ j).target) :
    localDbar (complexFibreRRsc dat c hc j) z =
      ∑ a : D.support, complexFibreMLFormCoeff C σ hSmooth (dat.chart a.val)
        ((complexFibreRRTailForms dat c).coeff a) j z := by
  set s := complexFibreRRTailPrimitive dat c hc
  have hs : complexFibreOpenLineDbar C σ hSmooth O ⊤ s = (complexFibreRRTailForms dat c).form :=
    (complexFibreRRTailForms_exists_primitive dat c hc).choose_spec
  have he : complexFibreOriginalLineCoefficient C σ hSmooth O s j =ᶠ[𝓝 z]
      complexFibreOpenLineZeroRepresentative C σ hSmooth O ⊤ s j := by
    filter_upwards [(φ j).open_target.mem_nhds hz] with w hw
    exact complexFibreOriginalLineCoefficient_eq_representative C σ hSmooth O s j hw
  have h1 := complexFibreOriginalLineDbarCoefficient_eq_representative C σ hSmooth O s j hz
  have h2 : complexFibreOriginalFormCoefficient C σ hSmooth O
      (complexFibreOpenLineDbar C σ hSmooth O ⊤ s) j z =
      ∑ a : D.support, complexFibreOriginalFormCoefficient C σ hSmooth O
        (complexFibreMLChartForm C σ hSmooth (dat.chart a.val)
          ((complexFibreRRTailForms dat c).coeff a) ((complexFibreRRTailForms dat c).smooth a)
          ((complexFibreRRTailForms dat c).compact a) ((complexFibreRRTailForms dat c).supp a))
        j z := by
    rw [hs, ComplexFibreRRChartForms.form, complexFibreRR_originalFormCoefficient_sum]
    rfl
  rw [complexFibreOriginalFormCoefficient_dbar, h1] at h2
  rw [complexFibreRR_localDbar_congr he, h2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [complexFibreMLChartForm_coefficient, if_pos hz]

end ArithCoh.Archimedean
