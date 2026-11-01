module

public import RequestProject.Jorgenson.Degeneration.PairZeroTorusMarking
public import RequestProject.Jorgenson.ForwardFlatTorusAreaCoordinates

/-!
# The area identity `⟨dW, dW⟩ = b` on the marked flat torus

* `flatChart_integral` (Lemma A): `∫_{target_k} ψ(chart_k⁻¹ z) dz = b ∫_{T} ψ dμ` for every flat
  chart `k` and continuous `ψ` (`μ` = product Haar measure on `(ℝ/ℤ)²`, total mass `1`): the period
  coordinates `(x, y) ↦ x + iby` have Jacobian `b`, and `ℝ → ℝ/ℤ` is measure preserving on
  `(t, t + 1)`;
* `markedChart_integral` (Lemma B): `∫_{|u|<2} ψ(proj(p + εu)) ε² du = b ∫ ψ dμ` for `ψ`
  supported in the marked chart source (affine change of variables, then Lemma A in the flat chart
  containing the marked disk);
* **`torusAreaIdentity : TorusAreaIdentity b hb`**: summing over a partition of unity.
-/

@[expose] public noncomputable section

open Set Topology Filter Complex MeasureTheory
open ArithCoh.Archimedean.AtlasPort.PaperJ.Torus
open ArithCoh.Jorgenson.Degeneration.FayBaseTate

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Degeneration.PairZero

variable (b : ℝ) (hb : 0 < b)

theorem torus_volume_univ : (volume : Measure FlatTorus) univ = 1 := by
  rw [Measure.volume_eq_prod, ← univ_prod_univ, Measure.prod_prod]
  simp

theorem coordHomeo_map_volume :
    Measure.map (coordHomeo 0 b hb) (volume : Measure (ℝ × ℝ)) =
      ENNReal.ofReal b⁻¹ • (volume : Measure ℂ) := by
  have h := ArithCoh.Jorgenson.ForwardFlatTorus.flatPeriodCoordinatePi_map_volume 0 b hb.ne'
  have he : ArithCoh.Jorgenson.ForwardFlatTorus.flatPeriodCoordinatePi 0 b =
      coordHomeo 0 b hb ∘ MeasurableEquiv.finTwoArrow := by
    funext x; rfl
  rw [he, ← Measure.map_map (coordHomeo 0 b hb).continuous.measurable
    MeasurableEquiv.finTwoArrow.measurable, (volume_preserving_finTwoArrow ℝ).map_eq] at h
  rw [h, abs_of_pos (inv_pos.mpr hb)]

/-- Integrals over `ℂ` in the period coordinates `(x, y) ↦ x + iby`. -/
theorem integral_coordHomeo (G : ℂ → ℝ) :
    ∫ z, G z = b * ∫ x : ℝ × ℝ, G (coordHomeo 0 b hb x) := by
  rw [← (coordHomeo 0 b hb).measurableEmbedding.integral_map, coordHomeo_map_volume b hb,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_pos.mpr hb).le, smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ hb.ne', one_mul]

theorem measurePreserving_mk2 (s t : ℝ) :
    MeasurePreserving (Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle))
      (volume.restrict (Ioo s (s + 1) ×ˢ Ioo t (t + 1))) (volume : Measure FlatTorus) := by
  rw [Measure.volume_eq_prod (ℝ) ℝ, ← Measure.prod_restrict,
    Measure.restrict_congr_set Ioo_ae_eq_Ioc, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
    Measure.volume_eq_prod UnitAddCircle UnitAddCircle]
  exact (UnitAddCircle.measurePreserving_mk s).prod (UnitAddCircle.measurePreserving_mk t)

/-- **Lemma A: integration in a flat chart.** -/
theorem flatChart_integral (k : Bool × Bool) {ψ : FlatTorus → ℝ} (hψ : Continuous ψ) :
    ∫ z in (torusChart 0 b hb k).target, ψ ((torusChart 0 b hb k).symm z) = b * ∫ p, ψ p := by
  rw [← integral_indicator (torusChart 0 b hb k).open_target.measurableSet,
    integral_coordHomeo b hb]
  congr 1
  set R := Ioo (offset k.1) (offset k.1 + 1) ×ˢ Ioo (offset k.2) (offset k.2 + 1)
  have hpt : ∀ x : ℝ × ℝ, (torusChart 0 b hb k).target.indicator
      (fun z => ψ ((torusChart 0 b hb k).symm z)) (coordHomeo 0 b hb x) =
      R.indicator (fun x => ψ (Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle) x)) x := by
    intro x
    have hre : (coordHomeo 0 b hb x).re = x.1 := by simp [coordHomeo_apply]
    have him : (coordHomeo 0 b hb x).im / b = x.2 := by
      simp [coordHomeo_apply]; field_simp
    have hmem : coordHomeo 0 b hb x ∈ (torusChart 0 b hb k).target ↔ x ∈ R := by
      rw [mem_torusChart_target, hre, him]
      simp [R, mem_prod, mem_Ioo]
    by_cases hx : x ∈ R
    · rw [indicator_of_mem (hmem.mpr hx), indicator_of_mem hx, torusChart_symm_apply,
        Homeomorph.symm_apply_apply]
      rfl
    · rw [indicator_of_notMem (fun h => hx (hmem.mp h)), indicator_of_notMem hx]
  simp_rw [hpt]
  rw [integral_indicator (isOpen_Ioo.prod isOpen_Ioo).measurableSet,
    ← (measurePreserving_mk2 (offset k.1) (offset k.2)).map_eq,
    integral_map (measurePreserving_mk2 (offset k.1) (offset k.2)).measurable.aemeasurable
      hψ.aestronglyMeasurable]

theorem markedChart_target_eq {k : Bool × Bool} {p : ℂ}
    (hball : Metric.ball p (2 * eps b) ⊆ (torusChart 0 b hb k).target) :
    (markedChart b hb k p).target = Metric.ball 0 2 := by
  ext u
  constructor
  · intro hu
    have hs := (markedChart b hb k p).map_target hu
    have hr := (markedChart b hb k p).right_inv hu
    simp only [markedChart, OpenPartialHomeomorph.restrOpen_source, mem_inter_iff,
      mem_preimage] at hs
    have h2 := hs.2.2
    have h3 : markedChart b hb k p ((markedChart b hb k p).symm u) ∈ Metric.ball (0 : ℂ) 2 := h2
    rw [hr] at h3
    exact h3
  · intro hu
    exact markedChart_target b hb hball (by simpa using hu)

/-- **Lemma B: integration in a marked chart**, for `ψ` supported in the chart source. -/
theorem markedChart_integral {k : Bool × Bool} {p : ℂ}
    (hball : Metric.ball p (2 * eps b) ⊆ (torusChart 0 b hb k).target)
    {ψ : FlatTorus → ℝ} (hψ : Continuous ψ) (hsupp : Function.support ψ ⊆ (markedChart b hb k p).source) :
    ∫ u in (markedChart b hb k p).target, ψ ((markedChart b hb k p).symm u) * eps b ^ 2 =
      b * ∫ q, ψ q := by
  have he := eps_pos b hb
  rw [markedChart_target_eq b hb hball, integral_mul_const]
  simp_rw [markedChart_symm_apply]
  set f : ℂ → ℝ := (Metric.ball p (2 * eps b)).indicator (fun W => ψ (proj b hb W))
  have hf : ∀ u : ℂ, (Metric.ball 0 2).indicator (fun u => ψ (proj b hb (p + eps b * u))) u =
      (fun v => f (p + v)) (eps b • u) := by
    intro u
    have hmem : p + (eps b • u) ∈ Metric.ball p (2 * eps b) ↔ u ∈ Metric.ball (0 : ℂ) 2 := by
      simp only [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, sub_zero, norm_smul,
        Real.norm_eq_abs, abs_of_pos he]
      constructor <;> intro h <;> nlinarith
    have hsm : (eps b • u : ℂ) = (eps b : ℂ) * u := Complex.real_smul
    by_cases hu : u ∈ Metric.ball (0 : ℂ) 2
    · simp only [f]
      rw [indicator_of_mem hu, indicator_of_mem (hmem.mpr hu), hsm]
    · simp only [f]
      rw [indicator_of_notMem hu, indicator_of_notMem (fun h => hu (hmem.mp h))]
  rw [← integral_indicator Metric.isOpen_ball.measurableSet]
  simp_rw [hf]
  rw [Measure.integral_comp_smul (volume : Measure ℂ) (fun v => f (p + v)) (eps b),
    integral_add_left_eq_self, Complex.finrank_real_complex]
  have hfint : ∫ v, f v = ∫ W in (torusChart 0 b hb k).target,
      ψ ((torusChart 0 b hb k).symm W) := by
    rw [← integral_indicator (torusChart 0 b hb k).open_target.measurableSet]
    congr 1
    funext W
    simp only [f, torusChart_symm_eq_proj]
    by_cases hW : W ∈ Metric.ball p (2 * eps b)
    · rw [indicator_of_mem hW, indicator_of_mem (hball hW)]
    · rw [indicator_of_notMem hW]
      by_cases hT : W ∈ (torusChart 0 b hb k).target
      · rw [indicator_of_mem hT]
        by_contra h0
        have hs := markedChart_source b hb (hsupp (Ne.symm h0))
        rw [← torusChart_symm_eq_proj b hb k, (torusChart 0 b hb k).right_inv hT] at hs
        exact hW hs.2
      · rw [indicator_of_notMem hT]
  rw [hfint, flatChart_integral b hb k hψ, smul_eq_mul]
  rw [abs_of_pos (by positivity)]
  field_simp

open scoped ComplexConjugate in
theorem torus_chartIntegral_dW (P : ArithCoh.Theta.ChartPartition (torusBaseAtlas b hb))
    (i : (torusBaseAtlas b hb).ι) :
    ArithCoh.Theta.chartIntegral _ (torusDW b hb)
      (torusDW b hb) i (P.toPartitionOfUnity i) =
      ((b * ∫ q, P.toPartitionOfUnity i q : ℝ) : ℂ) := by
  have hcont : Continuous (P.toPartitionOfUnity i : FlatTorus → ℝ) := (P.toPartitionOfUnity i).continuous
  have hsupp : Function.support (P.toPartitionOfUnity i : FlatTorus → ℝ) ⊆
      ((torusBaseAtlas b hb).chart i).source :=
    (subset_tsupport _).trans (P.subordinate i)
  unfold ArithCoh.Theta.chartIntegral
  have hcongr : ∀ z ∈ ((torusBaseAtlas b hb).chart i).target,
      ((P.toPartitionOfUnity i ((torusBaseAtlas b hb).chart i |>.symm z) : ℝ) : ℂ) *
        (torusDW b hb).1 i z *
        conj ((torusDW b hb).1 i z) =
      ((P.toPartitionOfUnity i ((torusBaseAtlas b hb).chart i |>.symm z) *
        Complex.normSq (chartScale b i) : ℝ) : ℂ) := by
    intro z hz
    rw [torusDW_apply b hb hz, mul_assoc,
      Complex.mul_conj, Complex.ofReal_mul]
  rw [setIntegral_congr_fun ((torusBaseAtlas b hb).chart i).open_target.measurableSet hcongr,
    integral_complex_ofReal]
  congr 1
  rcases i with k | (_ | _)
  · simp only [chartScale, map_one, mul_one]
    exact flatChart_integral b hb k hcont
  · have hn : Complex.normSq (chartScale b (.inr false)) = eps b ^ 2 := by
      simp [chartScale, Complex.normSq_ofReal, sq]
    rw [hn]
    exact markedChart_integral b hb (ball_first b hb) hcont hsupp
  · have hn : Complex.normSq (chartScale b (.inr true)) = eps b ^ 2 := by
      simp [chartScale, Complex.normSq_ofReal, sq]
    rw [hn]
    exact markedChart_integral b hb (ball_second b hb) hcont hsupp

/-- **The area identity holds.** -/
theorem torusAreaIdentity : TorusAreaIdentity b hb := by
  intro P
  letI := (torusBaseAtlas b hb).fintype
  rw [ArithCoh.Theta.formInner_eq_sum_chartIntegral]
  simp_rw [torus_chartIntegral_dW b hb P]
  rw [← Complex.ofReal_sum, ← Finset.mul_sum, ← integral_finset_sum]
  · have h1 : ∀ q : FlatTorus, ∑ i, (P.toPartitionOfUnity i q) = 1 := by
      intro q
      rw [← finsum_eq_sum_of_fintype]
      exact P.toPartitionOfUnity.sum_eq_one (mem_univ q)
    simp_rw [h1]
    simp [Measure.real, torus_volume_univ]
  · intro i _
    exact (P.toPartitionOfUnity i).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end ArithCoh.Jorgenson.Degeneration.PairZero
