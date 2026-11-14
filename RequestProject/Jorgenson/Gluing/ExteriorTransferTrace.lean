module

public import RequestProject.Jorgenson.Gluing.ExteriorTransferCutoff
public import RequestProject.Jorgenson.Gluing.ExteriorTransferFourier

/-!
# The exterior transfer, part 7: the traces (`γ_eq`) (T5/T6)

With the concrete cutoffs and the matched radii `r₁ = ρ₂`, `r₂ = |τ|/ρ₁`:

* on the first cap circle `|u| = ρ₂` the transferred section is the neck coefficient
  (`coeff_transferSec_first`), so the capped first trace is the fibre outer trace (`q = 1`);
* on the second cap circle `|w| = |τ|/ρ₁` it is `(√(-τ)/w) F(τ/w)` (`coeff_transferSec_second`),
  so (`circleCoeff_inversion`) the fibre inner trace is the capped second trace with the NS
  reflection `n ↦ −n−1` and the phase `p n = (√|τ| / √(-τ)) e^{-i n arg τ}` (`transferPhase`).

**`transfer_γ_eq`**: `γ_cap (E f) = (capFibreIso p 1)⁻¹ (γ_fib f)`.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology Manifold Real
open Set Filter
open ArithCoh.Archimedean.AtlasPort
open ArithCoh.Jorgenson.Degeneration ArithCoh.Jorgenson.Degeneration.Plumbing
open ArithCoh.Jorgenson.Degeneration.Conformal ArithCoh.Jorgenson.Surface
open ArithCoh.Jorgenson.Degeneration.SpinGeometry
open ArithCoh.Jorgenson.Gluing.ExteriorIso ArithCoh.Jorgenson.Gluing.NeckTrace
open ArithCoh.Jorgenson.Gluing.KreinAtlas ArithCoh.Jorgenson.Gluing.KreinAtlas.Realify
open ArithCoh.Jorgenson.Gluing.CollarDtN ArithCoh.Jorgenson.Gluing.CappedSplit
open ArithCoh.Jorgenson.Gluing.CappedHS

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.ExteriorTransfer

/-! ### The phase -/

theorem norm_neckSpinRoot (τ : Parameter) : ‖neckSpinRoot τ‖ = Real.sqrt ‖τ.value‖ := by
  have h : ‖neckSpinRoot τ‖ ^ 2 = ‖τ.value‖ := by
    rw [← norm_pow, neckSpinRoot_square, norm_neg]
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- The trace phase `p n = (√|τ| / √(-τ)) e^{-i n arg τ}`. -/
def transferPhase (τ : Parameter) (n : ℤ) : ℂ :=
  ((Real.sqrt ‖τ.value‖ : ℝ) : ℂ) / neckSpinRoot τ *
    Complex.exp (-(n : ℂ) * (Complex.arg τ.value : ℝ) * Complex.I)

theorem norm_transferPhase (τ : Parameter) (n : ℤ) : ‖transferPhase τ n‖ = 1 := by
  have hr := neckSpinRoot_ne_zero τ
  have hs : 0 < Real.sqrt ‖τ.value‖ := Real.sqrt_pos.mpr (norm_pos_iff.mpr τ.nonzero)
  rw [transferPhase, norm_mul, norm_div, norm_neckSpinRoot, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hs, div_self hs.ne', one_mul,
    show -(n : ℂ) * (Complex.arg τ.value : ℝ) * Complex.I =
      ((-(n : ℝ) * Complex.arg τ.value : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

theorem norm_one_phase (n : ℤ) : ‖(fun _ : ℤ => (1 : ℂ)) n‖ = 1 := by simp

theorem sqrt_ratio_identity {t ρ : ℝ} (ht : 0 < t) (hρ : 0 < ρ) :
    Real.sqrt t * Real.sqrt (t / ρ) / (t / ρ) = Real.sqrt ρ := by
  have hst := Real.sqrt_pos.mpr ht
  have hsρ := Real.sqrt_pos.mpr hρ
  rw [Real.sqrt_div ht.le]
  have e1 := Real.sq_sqrt ht.le
  have e2 := Real.sq_sqrt hρ.le
  field_simp
  rw [e1]
  nlinarith [e2]

section Trace

variable {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]
  [IsManifold complexModel ∞ X] [CompactSpace X]
  (B : BaseCharts X) {τ : Parameter} (S : FiniteHolAtlas X) (P : SpinAtlas S)
  (e₁ e₂ : S.ι) (he₁ : S.chart e₁ = B.first) (he₂ : S.chart e₂ = B.second)
  (hcharts : ∀ i, S.chart i ∈ complexGroupoid.maximalAtlas X)
  (f : complexFibreOpenSmoothLineZeroSubmodule (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts) ⊤)
  (K₁ K₂ : TransferCutoff τ)

/-! ### The transferred section in the two marked charts -/

include he₁ in
theorem first_target {u : ℂ} (hu : ‖u‖ < 1) : u ∈ (S.chart e₁).target := by
  rw [he₁]; exact B.first_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using hu.le)

include he₂ in
theorem second_target {w : ℂ} (hw : ‖w‖ < 1) : w ∈ (S.chart e₂).target := by
  rw [he₂]; exact B.second_disk (by simpa [Metric.mem_closedBall, dist_zero_right] using hw.le)

theorem coeff_transferSec_first {u : ℂ} (hu : ‖u‖ < 1) (hκ : K₁.κ u = 1) :
    complexFibreOriginalLineCoefficient (spinLineAtlas P)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ K₂ f) e₁ u =
      neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f u := by
  have ht := first_target B S e₁ he₁ hu
  have hx1 : B.first ((S.chart e₁).symm u) = u := by
    rw [← he₁]; exact (S.chart e₁).right_inv ht
  have hf : (S.chart e₁).symm u ∈ B.first.source := by
    rw [← he₁]; exact (S.chart e₁).map_target ht
  rw [coeff_transferSec B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ e₁ ht,
    transferFam_first B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ e₁ ht hf (by rw [hx1]; exact hu), hx1,
    P.self e₁ _ ((S.chart e₁).map_target ht), one_mul, capCoeff₁, hκ]
  simp

theorem coeff_transferSec_second {w : ℂ} (hw : ‖w‖ < 1) (hκ : K₂.κ w = 1) :
    complexFibreOriginalLineCoefficient (spinLineAtlas P)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ K₂ f) e₂ w =
      neckSpinRoot τ / w * neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f (τ.value / w) := by
  have ht := second_target B S e₂ he₂ hw
  have hx1 : B.second ((S.chart e₂).symm w) = w := by
    rw [← he₂]; exact (S.chart e₂).right_inv ht
  have hf : (S.chart e₂).symm w ∈ B.second.source := by
    rw [← he₂]; exact (S.chart e₂).map_target ht
  rw [coeff_transferSec B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ e₂ ht,
    transferFam_second B S P e₁ e₂ he₁ he₂ hcharts f K₁ K₂ e₂ ht hf (by rw [hx1]; exact hw), hx1,
    P.self e₂ _ ((S.chart e₂).map_target ht), one_mul, capCoeff₂, hκ]
  simp

/-! ### The traces -/

variable (A : AtlasMetric (baseMetricChart (X := X)))
  (Pt : ComplexFibreFiniteFramePartition (plumbingSpinLineAtlas B τ S P e₁ e₂ he₁ he₂ hcharts))
  (Pc : ComplexFibreFiniteFramePartition (spinLineAtlas P))
  {ρ₁ ρ₂ : ℝ} (h₁ : 4 * ‖τ.value‖ < ρ₁) (h₁₂ : ρ₁ < ρ₂) (h₂ : ρ₂ < 1 / 4) (L : ℝ)

theorem norm_cyl_log {r : ℝ} (hr : 0 < r) (θ : ℝ) : ‖cyl (Real.log r) θ‖ = r := by
  rw [norm_cyl, Real.exp_log hr]

/-- **The first cap trace is the fibre outer trace** (`r₁ = ρ₂`). -/
theorem traceCoord_first
    (k₁ : Real.sqrt 2 * capRadius L < ρ₂) (k₁' : ρ₂ < 1 / 4) {r₂ : ℝ}
    (k₂ : Real.sqrt 2 * capRadius L < r₂) (k₂' : r₂ < 1 / 4) (n : ℤ) :
    traceCoord (matchedCapCut B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂').T.c₁
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts (firstCut τ h₁ h₁₂ h₂) K₂ f) n =
      traceCoord (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₂ f n := by
  have hρ₂ : 0 < ρ₂ := by linarith [(mid_props τ h₁ h₁₂ h₂).2.2.2]
  unfold traceCoord
  congr 1
  apply circleCoeff_congr
  intro θ
  have hn := norm_cyl_log hρ₂ θ
  change complexFibreOriginalLineCoefficient (spinLineAtlas P) _ e₁ (cyl (Real.log ρ₂) θ) =
    neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f (cyl (Real.log ρ₂) θ)
  exact coeff_transferSec_first B S P e₁ e₂ he₁ he₂ hcharts f _ K₂ (by rw [hn]; linarith)
    (firstCut_one τ h₁ h₁₂ h₂ (by rw [hn]; linarith [(mid_props τ h₁ h₁₂ h₂).2.1]))

theorem traceWeight_reflect (n : ℤ) :
    traceWeight (((-n - 1 : ℤ) : ℝ) + 1 / 2) = traceWeight ((n : ℝ) + 1 / 2) := by
  rw [show (((-n - 1 : ℤ) : ℝ) + 1 / 2) = -((n : ℝ) + 1 / 2) by push_cast; ring]
  unfold traceWeight
  rw [abs_neg]

/-- **The fibre inner trace is the second cap trace, reflected** (`r₂ = |τ|/ρ₁`). -/
theorem traceCoord_second {r₁ : ℝ}
    (k₁ : Real.sqrt 2 * capRadius L < r₁) (k₁' : r₁ < 1 / 4)
    (k₂ : Real.sqrt 2 * capRadius L < ‖τ.value‖ / ρ₁) (k₂' : ‖τ.value‖ / ρ₁ < 1 / 4) (n : ℤ) :
    traceCoord (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₁ f n =
      transferPhase τ n *
        traceCoord (matchedCapCut B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂').T.c₂
          (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ (secondCut τ h₁ h₁₂ h₂) f) (-n - 1) := by
  obtain ⟨m1, m2, m3, hρ₁⟩ := mid_props τ h₁ h₁₂ h₂
  obtain ⟨s1, s2, s3, s4⟩ := second_radii τ h₁ h₁₂ h₂
  have ht : 0 < ‖τ.value‖ := norm_pos_iff.mpr τ.nonzero
  have hr₂ : 0 < ‖τ.value‖ / ρ₁ := div_pos ht hρ₁
  unfold traceCoord
  have hcongr : circleCoeff (‖τ.value‖ / ρ₁)
      (complexFibreOriginalLineCoefficient (spinLineAtlas P)
        (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ (secondCut τ h₁ h₁₂ h₂) f) e₂) (-n - 1) =
      circleCoeff (‖τ.value‖ / ρ₁)
        (fun w => neckSpinRoot τ / w * neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f (τ.value / w))
        (-n - 1) := by
    apply circleCoeff_congr
    intro θ
    have hn := norm_cyl_log hr₂ θ
    exact coeff_transferSec_second B S P e₁ e₂ he₁ he₂ hcharts f K₁ _ (by rw [hn]; linarith)
      (secondCut_one τ h₁ h₁₂ h₂ (by rw [hn]; linarith))
  have hinv := circleCoeff_inversion (neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f) hr₂ hρ₁
    (neckSpinRoot τ) τ.value (by field_simp)
    (continuous_coeff_cyl (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₁ f) (-n - 1)
  change ((NeckCircle.factor (nsCut B τ S P e₁ e₂ he₁ he₂ hcharts h₁ h₁₂ h₂).c₁ n : ℝ) : ℂ) *
      circleCoeff ρ₁ (neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f) n =
    transferPhase τ n *
      (((NeckCircle.factor (matchedCapCut B S hcharts A e₁ e₂ he₁ he₂ P L k₁ k₁' k₂ k₂').T.c₂
        (-n - 1) : ℝ) : ℂ) *
        circleCoeff (‖τ.value‖ / ρ₁)
          (complexFibreOriginalLineCoefficient (spinLineAtlas P)
            (transferSec B S P e₁ e₂ he₁ he₂ hcharts K₁ (secondCut τ h₁ h₁₂ h₂) f) e₂) (-n - 1))
  rw [hcongr, hinv, show -(-n - 1) - 1 = n by ring]
  unfold NeckCircle.factor
  change ((Real.sqrt (traceWeight ((n : ℝ) + 1 / 2)) * ρ₁ ^ (1 / 2 : ℝ) : ℝ) : ℂ) * _ =
    _ * (((Real.sqrt (traceWeight (((-n - 1 : ℤ) : ℝ) + 1 / 2)) *
      (‖τ.value‖ / ρ₁) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * _)
  rw [traceWeight_reflect, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hid := sqrt_ratio_identity ht hρ₁
  have hroot := neckSpinRoot_ne_zero τ
  have hr2c : ((‖τ.value‖ / ρ₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
  have hexp : Complex.exp (-(n : ℂ) * (Complex.arg τ.value : ℝ) * Complex.I) *
      Complex.exp (-(((-n - 1 : ℤ) : ℂ) + 1) * (Complex.arg τ.value : ℝ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]; push_cast; ring_nf; exact Complex.exp_zero
  set C := circleCoeff ρ₁ (neckCoeff B τ S P e₁ e₂ he₁ he₂ hcharts f) n
  set E1 := Complex.exp (-(n : ℂ) * (Complex.arg τ.value : ℝ) * Complex.I)
  set E2 := Complex.exp (-(((-n - 1 : ℤ) : ℂ) + 1) * (Complex.arg τ.value : ℝ) * Complex.I)
  set a := Real.sqrt (traceWeight ((n : ℝ) + 1 / 2))
  have hre : ((↑(Real.sqrt ‖τ.value‖) : ℂ) / neckSpinRoot τ * E1) *
      (((a * Real.sqrt (‖τ.value‖ / ρ₁) : ℝ) : ℂ) *
        (neckSpinRoot τ / ((‖τ.value‖ / ρ₁ : ℝ) : ℂ) * (E2 * C))) =
      ((a * (Real.sqrt ‖τ.value‖ * Real.sqrt (‖τ.value‖ / ρ₁) / (‖τ.value‖ / ρ₁)) : ℝ) : ℂ) * C *
        (E1 * E2) * (neckSpinRoot τ * (neckSpinRoot τ)⁻¹) := by
    push_cast; ring
  rw [transferPhase, hre, hexp, mul_inv_cancel₀ hroot, hid]
  push_cast; ring

end Trace

end ArithCoh.Jorgenson.Gluing.ExteriorTransfer
