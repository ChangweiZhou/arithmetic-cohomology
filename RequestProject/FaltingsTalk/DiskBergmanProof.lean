import RequestProject.FaltingsTalk.EmbeddedDiskBound
import RequestProject.FaltingsTalk.DiskBergmanStep
import RequestProject.FaltingsTalk.DiskBergmanRadial

/-! # Faltings talk §3, M4b: proof of `DiskBergmanBound`

`diskBergmanBound`: for the repo's `μ_can`, every embedded unit disk and `0 < r < 1`,
`∫_{|z|<r} log(r/|z|) dμ_can ≤ −log(1 − r²)/(2g)`.

Proof. `μ_can` has total mass one (`canonDensity_real_univ`). By `diskTransport`, the integral is
`(1/g) ∫_{|u|<r} Σ_j |ω_{j,ψ}(u)|² log(r/|u|) du` for an orthonormal basis `(ω_j)`. The Bergman
comparison `sum_diskForm_le` bounds the density by `1/(π(1−|u|²)²)`, and
`lintegral_ball_bergmanLog` evaluates the result.
-/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter Metric
open ArithCoh.Curves ArithCoh.Archimedean ArithCoh.RelativeCanonical
open ArithCoh.Faltings.RiemannRochConstruction
open scoped Topology ENNReal

namespace ArithCoh.FaltingsTalk

variable {K : Type} [Field K] [NumberField K]
  {C : LCIProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C.toProjectiveFlatRelativeCurve)}

local notation "C0" => C.toProjectiveFlatRelativeCurve
local notation "Pt" => ComplexRationalPoint C.toProjectiveFlatRelativeCurve σ
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

local instance diskBergmanProofTopology : TopologicalSpace Pt := complexRationalPointTopology C0 σ
local instance diskBergmanProofMeasurable : MeasurableSpace Pt := borel Pt
local instance diskBergmanProofBorel : BorelSpace Pt := ⟨rfl⟩

/-- `μ_can` is a probability measure on `X_σ`. -/
theorem canonDensity_real_univ (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C0 σ hSmooth) [Nonempty Pt] :
    Measure.real (complexFibreGlobalAreaMeasure C0 σ hSmooth O P (canonDensity hbpf)) univ = 1 := by
  rw [Measure.real, complexFibreGlobalAreaMeasure_univ]
  rw [← ENNReal.ofReal_toReal (a := ∑ i : P.frames, _) ?_]
  · rw [ENNReal.toReal_ofReal (by positivity)]
    rw [← Finset.sum_congr rfl fun i _ => ofReal_integral_eq_lintegral_ofReal
      (complexFibreSupportedAreaDensity_integrable C0 σ hSmooth O P (canonDensity hbpf) i)
      (Eventually.of_forall (complexFibreSupportedAreaDensity_nonneg C0 σ hSmooth O P _ i)),
      ← ENNReal.ofReal_sum_of_nonneg (fun i _ => integral_nonneg
        (complexFibreSupportedAreaDensity_nonneg C0 σ hSmooth O P _ i))]
    rw [ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => integral_nonneg
      (complexFibreSupportedAreaDensity_nonneg C0 σ hSmooth O P _ i))]
    exact complexFibreArakelovAreaWeight_integral_one C0 σ hSmooth hbpf P
  · exact ENNReal.sum_ne_top.mpr fun i _ => by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (complexFibreSupportedAreaDensity_integrable C0 σ hSmooth O P (canonDensity hbpf) i)
        (Eventually.of_forall (complexFibreSupportedAreaDensity_nonneg C0 σ hSmooth O P _ i))]
      exact ENNReal.ofReal_ne_top

theorem diskLogWeight_measurable {x : Pt} (ψ : EmbeddedUnitDisk C σ hSmooth x) (r : ℝ) :
    Measurable (diskLogWeight ψ r) := by
  classical
  set S := ψ.chart.source ∩ ψ.chart ⁻¹' ball (0 : ℂ) r
  have hS : IsOpen S := ψ.chart.continuousOn.isOpen_inter_preimage ψ.chart.open_source isOpen_ball
  set ψ' : Pt → ℂ := ψ.chart.source.piecewise ψ.chart 0
  have hψ' : Measurable ψ' :=
    ContinuousOn.measurable_piecewise ψ.chart.continuousOn continuousOn_const
      ψ.chart.open_source.measurableSet
  have hg : Measurable (fun z : ℂ => ENNReal.ofReal (Real.log (r / ‖z‖))) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have heq : diskLogWeight ψ r = S.indicator (fun q => ENNReal.ofReal (Real.log (r / ‖ψ' q‖))) := by
    funext q
    unfold diskLogWeight
    have hS' : S = ψ.chart.source ∩ {q | ‖ψ.chart q‖ < r} := by
      ext q; simp [S]
    rw [← hS']
    by_cases hq : q ∈ S
    · rw [indicator_of_mem hq, indicator_of_mem hq, show ψ' q = ψ.chart q from
        piecewise_eq_of_mem _ _ _ hq.1]
    · rw [indicator_of_notMem hq, indicator_of_notMem hq]
  rw [heq]
  exact (hg.comp hψ').indicator hS.measurableSet

/-- **`DiskBergmanBound` holds** (talk §3, Bergman/Fourier step). -/
theorem diskBergmanBound (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C0 σ hSmooth) :
    DiskBergmanBound P hbpf := by
  classical
  intro x ψ r hr0 hr1
  haveI : Nonempty Pt := ⟨x⟩
  have hg : (0 : ℝ) < complexFibreAnalyticGenus C0 σ hSmooth := by
    exact_mod_cast complexFibreAnalyticGenus_pos_of_basePointFree C0 σ hSmooth hbpf
  set g : ℝ := (complexFibreAnalyticGenus C0 σ hSmooth : ℝ)
  set b := stdOrthonormalBasis ℂ (ComplexFibreHolomorphicOneFormEnergySection C0 σ hSmooth P)
  unfold diskLogIntegral
  rw [canonDensity_real_univ P hbpf, inv_one, ENNReal.ofReal_one, one_mul,
    complexFibreGlobalAreaMeasure_lintegral C0 σ hSmooth O P _ _ (diskLogWeight_measurable ψ r)]
  have hpt : ∀ (k : P.frames) (z : ℂ),
      ENNReal.ofReal (complexFibrePartitionChartWeight C0 σ hSmooth O P k z *
        (canonDensity hbpf).weight k.val z) =
      ENNReal.ofReal g⁻¹ * ENNReal.ofReal (complexFibrePartitionChartWeight C0 σ hSmooth O P k z *
        ∑ a, Complex.normSq ((b a).val k.val z)) := by
    intro k z
    rw [complexFibreArakelovAreaDensity_weight,
      complexFibreArakelovAreaWeight_eq_basis C0 σ hSmooth P b, ← ENNReal.ofReal_mul
        (inv_nonneg.mpr hg.le)]
    congr 1; ring
  simp_rw [hpt, mul_assoc]
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [← Finset.mul_sum]
  have hT := diskTransport P (fun a => (b a : ComplexFibreUnitCorrectedHolomorphicOneForms
    C0 σ hSmooth)) ψ (diskLogWeight ψ r) (diskLogWeight_measurable ψ r)
    (fun p hp => indicator_of_notMem (fun h => hp h.1) _)
  rw [hT]
  have hbd : ∀ u ∈ ball (0 : ℂ) 1, ENNReal.ofReal (diskFormSq ψ (fun a => (b a :
      ComplexFibreUnitCorrectedHolomorphicOneForms C0 σ hSmooth)) u) *
        diskLogWeight ψ r (ψ.chart.symm u) ≤
      (ball (0 : ℂ) r).indicator
        (fun u => ENNReal.ofReal (Real.log (r / ‖u‖) / (Real.pi * (1 - ‖u‖ ^ 2) ^ 2))) u := by
    intro u hu
    have ht : u ∈ ψ.chart.target := by rw [ψ.target_eq]; exact hu
    have hs := ψ.chart.map_target ht
    have hr := ψ.chart.right_inv ht
    unfold diskLogWeight
    by_cases hur : ‖u‖ < r
    · rw [indicator_of_mem (show ψ.chart.symm u ∈ ψ.chart.source ∩ {q | ‖ψ.chart q‖ < r} from
          ⟨hs, by simp only [mem_setOf_eq, hr]; exact hur⟩),
        indicator_of_mem (mem_ball_zero_iff.mpr hur), hr]
      have hL : 0 ≤ Real.log (r / ‖u‖) := by
        rcases (norm_nonneg u).eq_or_lt with h | h
        · rw [← h, div_zero, Real.log_zero]
        · exact Real.log_nonneg ((one_le_div h).mpr hur.le)
      rw [mul_comm, ← ENNReal.ofReal_mul hL, div_eq_mul_one_div (Real.log _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (sum_diskForm_le P ψ b hu) hL)
    · rw [indicator_of_notMem (fun h => hur (by simpa [hr] using h.2)), mul_zero]
      exact zero_le _
  calc ENNReal.ofReal g⁻¹ * ∫⁻ u in ball (0 : ℂ) 1, _
      ≤ ENNReal.ofReal g⁻¹ * ∫⁻ u, (ball (0 : ℂ) r).indicator
          (fun u => ENNReal.ofReal (Real.log (r / ‖u‖) / (Real.pi * (1 - ‖u‖ ^ 2) ^ 2))) u := by
        refine mul_le_mul_left' ?_ _
        exact (setLIntegral_mono' measurableSet_ball hbd).trans (setLIntegral_le_lintegral _ _)
    _ = ENNReal.ofReal (-Real.log (1 - r ^ 2) / (2 * g)) := by
        rw [lintegral_indicator measurableSet_ball, lintegral_ball_bergmanLog hr0 hr1,
          ← ENNReal.ofReal_mul (inv_nonneg.mpr hg.le)]
        congr 1
        field_simp

/-- The embedded-disk bound, conditional only on `DiskGreenRotationBound`. -/
theorem embeddedDisk_logNorm_ge_of_rotation (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C0 σ hSmooth)
    (hConnected : PreconnectedSpace Pt)
    (hRot : DiskGreenRotationBound P (canonDensity hbpf) hConnected) {x : Pt}
    (ψ : EmbeddedUnitDisk C σ hSmooth x) :
    diskBoundConst (complexFibreAnalyticGenus C0 σ hSmooth : ℝ) ≤
      diskLogNorm P (canonDensity hbpf) hConnected ψ :=
  embeddedDisk_logNorm_ge P hbpf hConnected hRot (diskBergmanBound P hbpf) ψ

/-- The talk's inequality, conditional only on `DiskGreenRotationBound`. -/
theorem embeddedDisk_logNorm_gt_talk_of_rotation
    (P : ComplexFibreFiniteFramePartition C0 σ hSmooth O)
    (hbpf : ComplexFibreHolomorphicOneFormsBasePointFree C0 σ hSmooth)
    (hConnected : PreconnectedSpace Pt)
    (hRot : DiskGreenRotationBound P (canonDensity hbpf) hConnected) {x : Pt}
    (ψ : EmbeddedUnitDisk C σ hSmooth x) :
    -2 * (1 + Real.log (complexFibreAnalyticGenus C0 σ hSmooth : ℝ)) /
        (complexFibreAnalyticGenus C0 σ hSmooth : ℝ) <
      diskLogNorm P (canonDensity hbpf) hConnected ψ :=
  embeddedDisk_logNorm_gt_talk P hbpf hConnected hRot (diskBergmanBound P hbpf) ψ

end ArithCoh.FaltingsTalk
