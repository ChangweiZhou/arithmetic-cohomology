module

public import RequestProject.Archimedean.ChartWirtinger
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# The multiplicative function of a planar segment (reusable for L2′ and L3)

Planar part of the per-segment construction of jacobian-variety (`JacobianChallenge.Surface.Seg.E`,
`Surface/SegmentFn.lean`, MIT licence, https://github.com/tangentproofs/jacobian-variety), re-done here.

For a segment `[a, b]` and a smooth cutoff `χ` equal to `1` on an open `U ⊇ [a, b]`:
* `segRatio a b z = (z − b)/(z − a)`; off the segment it lies in the slit plane (`segRatio_mem_slitPlane`),
  so `segLog = log ∘ segRatio` is holomorphic there;
* `segExp χ a b = exp (χ · segLog)`: never zero; `= segRatio` on `U ∖ {a, b}` (`segExp_eq_ratio`), `= 1` off the
  support of `χ`; `C^∞` off `{a, b}` (`segExp_contDiffAt`);
* `segTheta χ a b = segLog · ∂̄χ`: a `C^∞` function (`segTheta_contDiff`) vanishing on `U`, with
  `∂̄ segExp = segExp · segTheta` off `{a, b}` (`localDbar_segExp`);
* vertex behaviour: `segExp z · (z − a) = z − b` on `U ∖ {a, b}`.
-/

@[expose] public noncomputable section

open Set Complex Filter
open scoped Topology ContDiff
open ArithCoh.Archimedean

namespace ArithCoh.Theta

/-- `(z − b)/(z − a)`. -/
def segRatio (a b z : ℂ) : ℂ := (z - b) / (z - a)

theorem segRatio_mem_slitPlane {a b z : ℂ} (hz : z ∉ segment ℝ a b) :
    segRatio a b z ∈ slitPlane := by
  have hza : z - a ≠ 0 := sub_ne_zero.2 fun h => hz (h ▸ left_mem_segment ℝ a b)
  rw [mem_slitPlane_iff_not_le_zero]
  intro hle
  apply hz
  obtain ⟨hre, him⟩ := Complex.le_def.1 hle
  set t := -(segRatio a b z).re with ht_def
  have ht : 0 ≤ t := by simp only [ht_def, zero_re] at hre ⊢; linarith
  have hr : segRatio a b z = -(t : ℂ) := Complex.ext (by simp [ht_def]) (by simpa using him)
  have heq : z - b = -(t : ℂ) * (z - a) := by rw [← hr, segRatio, div_mul_cancel₀ _ hza]
  have h1 : (1 + t : ℝ) ≠ 0 := by positivity
  refine ⟨t / (1 + t), 1 / (1 + t), by positivity, by positivity, by field_simp; ring, ?_⟩
  rw [Complex.real_smul, Complex.real_smul]
  push_cast
  have h1' : (1 + (t : ℂ)) ≠ 0 := by exact_mod_cast h1
  field_simp
  linear_combination -heq

/-- `log ((z − b)/(z − a))`. -/
def segLog (a b z : ℂ) : ℂ := Complex.log (segRatio a b z)

theorem segLog_differentiableAt {a b z : ℂ} (hz : z ∉ segment ℝ a b) :
    DifferentiableAt ℂ (segLog a b) z := by
  have hza : z - a ≠ 0 := sub_ne_zero.2 fun h => hz (h ▸ left_mem_segment ℝ a b)
  exact (differentiableAt_log (segRatio_mem_slitPlane hz)).comp z
    ((differentiableAt_id.sub_const b).div (differentiableAt_id.sub_const a) hza)

theorem isCompact_segment' (a b : ℂ) : IsCompact (segment ℝ a b) := by
  rw [segment_eq_image]
  exact isCompact_Icc.image (by fun_prop)

theorem isOpen_compl_segment (a b : ℂ) : IsOpen (segment ℝ a b)ᶜ :=
  (isCompact_segment' a b).isClosed.isOpen_compl

theorem segLog_contDiffAt {a b z : ℂ} (hz : z ∉ segment ℝ a b) :
    ContDiffAt ℝ ∞ (segLog a b) z := by
  have hd : DifferentiableOn ℂ (segLog a b) (segment ℝ a b)ᶜ := fun w hw =>
    (segLog_differentiableAt hw).differentiableWithinAt
  exact ((hd.analyticAt ((isOpen_compl_segment a b).mem_nhds hz)).contDiffAt.restrict_scalars ℝ)

/-- A smooth cutoff, equal to `1` on an open neighbourhood `U` of the segment. -/
structure SegCutoff (a b : ℂ) where
  χ : ℂ → ℝ
  smooth : ContDiff ℝ ∞ χ
  U : Set ℂ
  isOpen : IsOpen U
  seg_sub : segment ℝ a b ⊆ U
  eq_one : ∀ z ∈ U, χ z = 1

variable {a b : ℂ} (c : SegCutoff a b)

/-- `exp (χ · log ((z − b)/(z − a)))`. -/
def segExp (z : ℂ) : ℂ := cexp ((c.χ z : ℂ) * segLog a b z)

/-- `log ((z − b)/(z − a)) · ∂̄χ`. -/
def segTheta (z : ℂ) : ℂ := segLog a b z * localDbar (fun w => (c.χ w : ℂ)) z

theorem segExp_ne_zero (z : ℂ) : segExp c z ≠ 0 := Complex.exp_ne_zero _

theorem segRatio_ne_zero {z : ℂ} (hza : z ≠ a) (hzb : z ≠ b) : segRatio a b z ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 hzb) (sub_ne_zero.2 hza)

theorem segExp_eq_ratio {z : ℂ} (hz : z ∈ c.U) (hza : z ≠ a) (hzb : z ≠ b) :
    segExp c z = segRatio a b z := by
  rw [segExp, c.eq_one z hz, Complex.ofReal_one, one_mul, segLog,
    Complex.exp_log (segRatio_ne_zero hza hzb)]

theorem segExp_eq_one {z : ℂ} (hz : c.χ z = 0) : segExp c z = 1 := by
  rw [segExp, hz, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- Vertex behaviour: `segExp z · (z − a) = z − b` near the segment. -/
theorem segExp_mul_sub {z : ℂ} (hz : z ∈ c.U) (hza : z ≠ a) (hzb : z ≠ b) :
    segExp c z * (z - a) = z - b := by
  rw [segExp_eq_ratio c hz hza hzb, segRatio, div_mul_cancel₀ _ (sub_ne_zero.2 hza)]

theorem segExp_eventuallyEq_ratio {z : ℂ} (hz : z ∈ c.U) (hza : z ≠ a) (hzb : z ≠ b) :
    segExp c =ᶠ[𝓝 z] segRatio a b := by
  have hopen : IsOpen (c.U ∩ ({a}ᶜ ∩ {b}ᶜ)) :=
    c.isOpen.inter (isOpen_compl_singleton.inter isOpen_compl_singleton)
  filter_upwards [hopen.mem_nhds ⟨hz, hza, hzb⟩] with w hw
  exact segExp_eq_ratio c hw.1 hw.2.1 hw.2.2

theorem segRatio_differentiableAt {z : ℂ} (hza : z ≠ a) : DifferentiableAt ℂ (segRatio a b) z :=
  (differentiableAt_id.sub_const b).div (differentiableAt_id.sub_const a) (sub_ne_zero.2 hza)

theorem segRatio_contDiffAt {z : ℂ} (hza : z ≠ a) : ContDiffAt ℝ ∞ (segRatio a b) z := by
  have hd : DifferentiableOn ℂ (segRatio a b) {a}ᶜ := fun w hw =>
    (segRatio_differentiableAt hw).differentiableWithinAt
  exact (hd.analyticAt (isOpen_compl_singleton.mem_nhds hza)).contDiffAt.restrict_scalars ℝ

theorem chi_contDiff : ContDiff ℝ ∞ (fun w => (c.χ w : ℂ)) :=
  ofRealCLM.contDiff.comp c.smooth

/-- `segExp` is `C^∞` off the endpoints. -/
theorem segExp_contDiffAt {z : ℂ} (hza : z ≠ a) (hzb : z ≠ b) :
    ContDiffAt ℝ ∞ (segExp c) z := by
  by_cases hz : z ∈ c.U
  · exact (segRatio_contDiffAt hza).congr_of_eventuallyEq (segExp_eventuallyEq_ratio c hz hza hzb)
  · have hzs : z ∉ segment ℝ a b := fun h => hz (c.seg_sub h)
    exact (Complex.contDiff_exp.contDiffAt).comp z
      ((chi_contDiff c).contDiffAt.mul (segLog_contDiffAt hzs))

theorem localDbar_chi_eq_zero {z : ℂ} (hz : z ∈ c.U) :
    localDbar (fun w => (c.χ w : ℂ)) z = 0 := by
  have hev : (fun w => (c.χ w : ℂ)) =ᶠ[𝓝 z] fun _ => (1 : ℂ) := by
    filter_upwards [c.isOpen.mem_nhds hz] with w hw
    rw [c.eq_one w hw, Complex.ofReal_one]
  rw [localDbar, hev.fderiv_eq]
  simp

theorem segTheta_eq_zero {z : ℂ} (hz : z ∈ c.U) : segTheta c z = 0 := by
  rw [segTheta, localDbar_chi_eq_zero c hz, mul_zero]

theorem localDbar_contDiff {f : ℂ → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z => localDbar f z) := by
  have h := hf.fderiv_right (m := ∞) (by simp)
  exact (dbarCoefficient.restrictScalars ℝ).contDiff.comp h

/-- `segTheta` is `C^∞` on all of `ℂ`. -/
theorem segTheta_contDiff : ContDiff ℝ ∞ (segTheta c) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ c.U
  · have hev : segTheta c =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
      filter_upwards [c.isOpen.mem_nhds hz] with w hw
      exact segTheta_eq_zero c hw
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hzs : z ∉ segment ℝ a b := fun h => hz (c.seg_sub h)
    exact (segLog_contDiffAt hzs).mul (localDbar_contDiff (chi_contDiff c)).contDiffAt

theorem localDbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ}
    (hf : DifferentiableAt ℂ f z) : localDbar f z = 0 := by
  rw [localDbar, (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv, dbarCoefficient_apply]
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, one_mul]
  rw [← mul_assoc, I_mul_I]
  ring

/-- **`∂̄ segExp = segExp · segTheta`** off the endpoints. -/
theorem localDbar_segExp {z : ℂ} (hza : z ≠ a) (hzb : z ≠ b) :
    localDbar (segExp c) z = segExp c z * segTheta c z := by
  by_cases hz : z ∈ c.U
  · rw [segTheta_eq_zero c hz, mul_zero, localDbar,
      (segExp_eventuallyEq_ratio c hz hza hzb).fderiv_eq, ← localDbar]
    exact localDbar_eq_zero_of_differentiableAt (segRatio_differentiableAt hza)
  · have hzs : z ∉ segment ℝ a b := fun h => hz (c.seg_sub h)
    have hχ : DifferentiableAt ℝ (fun w => (c.χ w : ℂ)) z :=
      (chi_contDiff c).differentiable (by simp) z
    have hL := segLog_differentiableAt hzs
    have hg : HasFDerivAt (fun w => (c.χ w : ℂ) * segLog a b w)
        ((c.χ z : ℂ) • (fderiv ℝ (segLog a b) z) + segLog a b z • fderiv ℝ (fun w => (c.χ w : ℂ)) z)
        z := hχ.hasFDerivAt.mul (hL.restrictScalars ℝ).hasFDerivAt
    have hexp := hg.cexp
    change dbarCoefficient (fderiv ℝ (fun x => cexp ((c.χ x : ℂ) * segLog a b x)) z) = _
    rw [hexp.fderiv, segTheta]
    have hL0 : dbarCoefficient (fderiv ℝ (segLog a b) z) = 0 := localDbar_eq_zero_of_differentiableAt hL
    simp only [map_smul, map_add, smul_eq_mul, hL0, mul_zero, zero_add]
    rfl

end ArithCoh.Theta
