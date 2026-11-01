module

public import RequestProject.Jorgenson.Gluing.NeckTraceFourier
public import RequestProject.Jorgenson.Gluing.FlatNeckMetric
public import RequestProject.Jorgenson.Surface.AtlasPort.SupportedDensityPartition
public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedLineEnergy

/-!
# Localizing the AtlasPort energies to one chart (gluing route, item B4b, part 2)

For a smooth cutoff `η : ℂ → [0,1]` with compact support inside the target of a frame chart `j`,
the chart integral of `η` times the energy density in chart `j` is bounded by the global
AtlasPort energy:

* `integral_cutoff_mul_scalarDensity_le`:
  `∫ η · A_j H_j |f_j|² ≤ complexFibreIntegratedScalarEnergy f`;
* `integral_cutoff_mul_dbarDensity_le`:
  `∫ η · H_j |∂̄ f_j|² ≤ complexFibreIntegratedDbarEnergy f`.

Proof: extend `η` by zero to the surface (`chartExtend`), collapse the finite partition integral
of `η · density` to the chart `j` (`complexFibreSupportedDensity_partition_integral`, using the
actual chart transitions and `P.sum_one`), and compare with the partition integral of the density
itself (`0 ≤ η ≤ 1`).

From this and the positivity of `A` and `H` on a compact annulus inside the chart:
`integral_annulus_energyDensity_le` bounds `∫_{annulus} (|∂̄ f_j|² + |f_j|²)` by a constant times
the graph energy `DbarEnergy f + ScalarEnergy f`.
-/

@[expose] public noncomputable section

open scoped ContDiff Topology
open Set MeasureTheory Filter ArithCoh.Archimedean.AtlasPort

set_option linter.unusedSectionVars false

namespace ArithCoh.Jorgenson.Gluing.NeckTrace

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)
  (P : ComplexFibreFiniteFramePartition 𝔛)

/-- **Partition collapse with a cutoff.** For a nonnegative density family `D` with the
area-density transition law, continuous on each target and zero off it, and a smooth cutoff
`η ∈ [0,1]` compactly supported in the target of `j`,
`∫ η D_j ≤ Σ_i ∫ w_i D_i`. -/
theorem integral_cutoff_mul_le_partition (j : 𝔛.ι) (D : 𝔛.ι → ℂ → ℝ)
    (hD0 : ∀ i z, z ∉ (complexFibreLineFrameChart 𝔛 i).target → D i z = 0)
    (hDpos : ∀ i z, 0 ≤ D i z)
    (hDc : ∀ i, ContinuousOn (D i) (complexFibreLineFrameChart 𝔛 i).target)
    (hDt : ∀ i z, z ∈ ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)).source →
      D i z = Complex.normSq (deriv ((complexFibreLineFrameChart 𝔛 i).symm.trans
        (complexFibreLineFrameChart 𝔛 j)) z) *
        D j (((complexFibreLineFrameChart 𝔛 i).symm.trans (complexFibreLineFrameChart 𝔛 j)) z))
    {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ (complexFibreLineFrameChart 𝔛 j).target)
    (hη01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) :
    ∫ z, η z * D j z ≤ ∑ i : P.frames, ∫ z, complexFibrePartitionChartWeight 𝔛 P i z * D i.val z := by
  classical
  set φ := complexFibreLineFrameChart 𝔛
  set ψ : 𝔐 → ℝ := Gluing.chartExtend 𝔛 j η
  have hψ01 : ∀ p, 0 ≤ ψ p ∧ ψ p ≤ 1 := by
    intro p
    by_cases hp : p ∈ (φ j).source
    · rw [show ψ p = η (φ j p) from Gluing.chartExtend_of_mem 𝔛 j hp]; exact hη01 _
    · rw [show ψ p = 0 from Gluing.chartExtend_of_not_mem 𝔛 j hp]; exact ⟨le_rfl, zero_le_one⟩
  have hψs := Gluing.chartExtend_frameSmooth 𝔛 j hη hηc hηs
  -- the real integrands
  have hcont : ∀ i : P.frames, Continuous fun z =>
      complexFibrePartitionChartWeight 𝔛 P i z * (ψ ((φ i.val).symm z) * D i.val z) := by
    intro i
    exact chartSupportedRealProduct_continuous (Ω := complexFibreLineFrameTarget 𝔛 i.val)
      (complexFibrePartitionChartWeight_contDiff 𝔛 P i).continuous
      ((complexFibrePartitionChartWeight_tsupport 𝔛 P i).trans
        (complexFibrePartitionChartCompact_subset 𝔛 P i))
      ((hψs i.val).continuousOn.mul (hDc i.val))
  have hint : ∀ i : P.frames, Integrable fun z =>
      complexFibrePartitionChartWeight 𝔛 P i z * (ψ ((φ i.val).symm z) * D i.val z) := fun i =>
    (hcont i).integrable_of_hasCompactSupport
      (complexFibrePartitionChartWeight_hasCompactSupport 𝔛 P i).mul_right
  have hint' : ∀ i : P.frames, Integrable fun z =>
      complexFibrePartitionChartWeight 𝔛 P i z * D i.val z := by
    intro i
    refine (chartSupportedRealProduct_continuous (Ω := complexFibreLineFrameTarget 𝔛 i.val)
      (complexFibrePartitionChartWeight_contDiff 𝔛 P i).continuous
      ((complexFibrePartitionChartWeight_tsupport 𝔛 P i).trans
        (complexFibrePartitionChartCompact_subset 𝔛 P i)) (hDc i.val)).integrable_of_hasCompactSupport
      (complexFibrePartitionChartWeight_hasCompactSupport 𝔛 P i).mul_right
  -- the collapse
  have hcol := complexFibreSupportedDensity_partition_integral 𝔛 P j
    (fun i z => ((ψ ((φ i).symm z) * D i z : ℝ) : ℂ))
    (fun i z hz => by simp [hD0 i z hz])
    (fun i z _ hzj => by
      simp [show ψ ((φ i).symm z) = 0 from Gluing.chartExtend_of_not_mem 𝔛 j hzj])
    (fun i z hz => by
      have hinv : (φ j).symm (((φ i).symm.trans (φ j)) z) = (φ i).symm z :=
        (φ j).left_inv hz.2
      simp only [φ] at hinv ⊢
      rw [hinv, hDt i z hz]
      push_cast; ring)
    (fun i => by
      have := (hint i).ofReal (𝕜 := ℂ)
      simpa [Complex.ofReal_mul, mul_assoc] using this)
  have hlhs : (∑ i : P.frames, ∫ z : ℂ, (complexFibrePartitionChartWeight 𝔛 P i z : ℂ) *
      ((ψ ((φ i.val).symm z) * D i.val z : ℝ) : ℂ)) =
      ((∑ i : P.frames, ∫ z, complexFibrePartitionChartWeight 𝔛 P i z *
        (ψ ((φ i.val).symm z) * D i.val z) : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_complex_ofReal]
    push_cast; rfl
  have hrhs : ∫ z : ℂ, ((ψ ((φ j).symm z) * D j z : ℝ) : ℂ) = ((∫ z, η z * D j z : ℝ) : ℂ) := by
    rw [integral_complex_ofReal]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ (φ j).target
    · simp only
      rw [show ψ ((φ j).symm z) = η (φ j ((φ j).symm z)) from
        Gluing.chartExtend_of_mem 𝔛 j ((φ j).map_target hz), (φ j).right_inv hz]
    · simp [hD0 j z hz]
  rw [hlhs, hrhs] at hcol
  have heq := Complex.ofReal_injective hcol
  rw [← heq]
  refine Finset.sum_le_sum fun i _ => integral_mono (hint i) (hint' i) fun z => ?_
  have hw := complexFibrePartitionChartWeight_nonneg 𝔛 P i z
  have := hψ01 ((φ i.val).symm z)
  have := hDpos i.val z
  dsimp only
  nlinarith [mul_nonneg hw (hDpos i.val z)]

variable (A : ComplexFibreSmoothAreaDensity 𝔛) (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

/-- The smooth chart representative of a smooth section in the chart `j`. -/
def chartRep (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : 𝔛.ι) : ℂ → ℂ :=
  complexFibreOpenLineZeroRepresentative 𝔛 ⊤ f j

theorem chartRep_contDiffOn (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (j : 𝔛.ι) :
    ContDiffOn ℝ ∞ (chartRep 𝔛 f j) (complexFibreLineFrameChart 𝔛 j).target := by
  have h := (complexFibreOpenLineZeroRepresentative_spec 𝔛 ⊤ f j).1
  have e : (complexFibreOpenLineFrameChart 𝔛 ⊤ j).target =
      (complexFibreLineFrameChart 𝔛 j).target := by
    rw [complexFibreOpenLineFrameChart_target]; simp
  rw [e] at h
  exact h

theorem scalarDensity_zero_off (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) (z : ℂ)
    (hz : z ∉ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreLineScalarEnergyDensity 𝔛 A H f i z = 0 := by
  classical
  simp [complexFibreLineScalarEnergyDensity, complexFibreOriginalLineCoefficient, dif_neg hz]

theorem dbarDensity_zero_off (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) (z : ℂ)
    (hz : z ∉ (complexFibreLineFrameChart 𝔛 i).target) :
    complexFibreLineDbarEnergyDensity 𝔛 H f i z = 0 := by
  classical
  simp [complexFibreLineDbarEnergyDensity, complexFibreOriginalLineDbarCoefficient, dif_neg hz]

theorem scalarDensity_nonneg (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) (z : ℂ) :
    0 ≤ complexFibreLineScalarEnergyDensity 𝔛 A H f i z := by
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · exact mul_nonneg (A.positive i z hz).le (mul_nonneg (H.positive i z hz).le
      (Complex.normSq_nonneg _))
  · rw [scalarDensity_zero_off 𝔛 A H f i z hz]

theorem dbarDensity_nonneg (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤) (i : 𝔛.ι) (z : ℂ) :
    0 ≤ complexFibreLineDbarEnergyDensity 𝔛 H f i z := by
  by_cases hz : z ∈ (complexFibreLineFrameChart 𝔛 i).target
  · exact mul_nonneg (H.positive i z hz).le (Complex.normSq_nonneg _)
  · rw [dbarDensity_zero_off 𝔛 H f i z hz]

variable {𝔛}

/-- **Localized scalar energy.** -/
theorem integral_cutoff_mul_scalarDensity_le (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (j : 𝔛.ι) {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ (complexFibreLineFrameChart 𝔛 j).target)
    (hη01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) :
    ∫ z, η z * complexFibreLineScalarEnergyDensity 𝔛 A H f j z ≤
      complexFibreIntegratedScalarEnergy 𝔛 P A H f :=
  integral_cutoff_mul_le_partition 𝔛 P j (complexFibreLineScalarEnergyDensity 𝔛 A H f)
    (scalarDensity_zero_off 𝔛 A H f) (scalarDensity_nonneg 𝔛 A H f)
    (complexFibreLineScalarEnergyDensity_continuousOn 𝔛 A H f)
    (fun i z hz => complexFibreLineScalarEnergyDensity_transition 𝔛 A H f i j hz) hη hηc hηs hη01

/-- **Localized ∂̄-energy.** -/
theorem integral_cutoff_mul_dbarDensity_le (f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤)
    (j : 𝔛.ι) {η : ℂ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ (complexFibreLineFrameChart 𝔛 j).target)
    (hη01 : ∀ z, 0 ≤ η z ∧ η z ≤ 1) :
    ∫ z, η z * complexFibreLineDbarEnergyDensity 𝔛 H f j z ≤
      complexFibreIntegratedDbarEnergy 𝔛 P H f :=
  integral_cutoff_mul_le_partition 𝔛 P j (complexFibreLineDbarEnergyDensity 𝔛 H f)
    (dbarDensity_zero_off 𝔛 H f) (dbarDensity_nonneg 𝔛 H f)
    (complexFibreLineDbarEnergyDensity_continuousOn 𝔛 H f)
    (fun i z hz => complexFibreLineDbarEnergyDensity_transition 𝔛 H f i j hz) hη hηc hηs hη01

/-- **The annulus energy is controlled by the graph energy.** For a compact `K` inside the target
of the chart `j` there is `C` with `∫_K (|∂̄ F|² + |F|²) ≤ C (DbarEnergy f + ScalarEnergy f)` for
every smooth section `f`, `F` its chart representative. -/
theorem exists_integral_energyDensity_le (j : 𝔛.ι) {K : Set ℂ} (hK : IsCompact K)
    (hKj : K ⊆ (complexFibreLineFrameChart 𝔛 j).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤,
      ∫ z in K, energyDensity (chartRep 𝔛 f j) z ≤
        C * (complexFibreIntegratedDbarEnergy 𝔛 P H f +
          complexFibreIntegratedScalarEnergy 𝔛 P A H f) := by
  set T := (complexFibreLineFrameChart 𝔛 j).target
  rcases K.eq_empty_or_nonempty with hKe | hKn
  · refine ⟨0, le_rfl, fun f => ?_⟩
    simp [hKe]
  have hAHc : ContinuousOn (fun z => min (A.weight j z * H.weight j z) (H.weight j z)) K :=
    (ContinuousOn.inf ((A.smooth j).continuousOn.mul (H.smooth j).continuousOn)
      (H.smooth j).continuousOn).mono hKj
  obtain ⟨z₀, hz₀K, hz₀⟩ := hK.exists_isMinOn hKn hAHc
  set c := min (A.weight j z₀ * H.weight j z₀) (H.weight j z₀)
  have hc : 0 < c := lt_min (mul_pos (A.positive j z₀ (hKj hz₀K)) (H.positive j z₀ (hKj hz₀K)))
    (H.positive j z₀ (hKj hz₀K))
  obtain ⟨η, hη, hηc, hηs, hη01, hη1⟩ :=
    Gluing.exists_chart_bump hK (complexFibreLineFrameChart 𝔛 j).open_target hKj
  refine ⟨c⁻¹, (inv_pos.mpr hc).le, fun f => ?_⟩
  set F := chartRep 𝔛 f j
  set D : ℂ → ℝ := fun z => complexFibreLineDbarEnergyDensity 𝔛 H f j z +
    complexFibreLineScalarEnergyDensity 𝔛 A H f j z
  have hDc : ContinuousOn D T :=
    (complexFibreLineDbarEnergyDensity_continuousOn 𝔛 H f j).add
      (complexFibreLineScalarEnergyDensity_continuousOn 𝔛 A H f j)
  have hηD : Continuous fun z => η z * D z :=
    chartSupportedRealProduct_continuous (Ω := complexFibreLineFrameTarget 𝔛 j)
      hη.continuous hηs hDc
  have hηDi : Integrable fun z => η z * D z :=
    hηD.integrable_of_hasCompactSupport hηc.mul_right
  have hpt : ∀ z ∈ K, energyDensity F z ≤ c⁻¹ * (η z * D z) := by
    intro z hz
    have hzT := hKj hz
    rw [hη1 hz, Pi.one_apply, one_mul]
    have h1 := hz₀ hz
    simp only [mem_setOf_eq] at h1
    have hcA : c ≤ A.weight j z * H.weight j z := h1.trans (min_le_left _ _)
    have hcH : c ≤ H.weight j z := h1.trans (min_le_right _ _)
    rw [le_inv_mul_iff₀ hc]
    simp only [D, energyDensity, complexFibreLineDbarEnergyDensity,
      complexFibreLineScalarEnergyDensity,
      complexFibreOriginalLineDbarCoefficient_eq_representative 𝔛 f j hzT,
      complexFibreOriginalLineCoefficient_eq_representative 𝔛 f j hzT, Complex.normSq_eq_norm_sq]
    change c * (‖ArithCoh.Archimedean.localDbar F z‖ ^ 2 + ‖F z‖ ^ 2) ≤
      H.weight j z * ‖ArithCoh.Archimedean.localDbar F z‖ ^ 2 + A.weight j z * (H.weight j z * ‖F z‖ ^ 2)
    nlinarith [sq_nonneg ‖ArithCoh.Archimedean.localDbar F z‖, sq_nonneg ‖F z‖]
  have hEc : ContinuousOn (energyDensity F) T :=
    continuousOn_energyDensity (complexFibreLineFrameChart 𝔛 j).open_target
      ((chartRep_contDiffOn 𝔛 f j).of_le (by simp))
  calc ∫ z in K, energyDensity F z ≤ ∫ z in K, c⁻¹ * (η z * D z) :=
        setIntegral_mono_on ((hEc.mono hKj).integrableOn_compact hK)
          ((hηDi.const_mul _).integrableOn) hK.isClosed.measurableSet hpt
    _ ≤ ∫ z, c⁻¹ * (η z * D z) :=
        setIntegral_le_integral (hηDi.const_mul _) (Eventually.of_forall fun z =>
          mul_nonneg (inv_pos.mpr hc).le (mul_nonneg (hη01 z).1
            (add_nonneg (dbarDensity_nonneg 𝔛 H f j z) (scalarDensity_nonneg 𝔛 A H f j z))))
    _ = c⁻¹ * ((∫ z, η z * complexFibreLineDbarEnergyDensity 𝔛 H f j z) +
          ∫ z, η z * complexFibreLineScalarEnergyDensity 𝔛 A H f j z) := by
        rw [integral_const_mul, ← integral_add]
        · simp only [D, mul_add]
        · exact (chartSupportedRealProduct_continuous
            (Ω := complexFibreLineFrameTarget 𝔛 j) hη.continuous hηs
            (complexFibreLineDbarEnergyDensity_continuousOn 𝔛 H f j)).integrable_of_hasCompactSupport
            hηc.mul_right
        · exact (chartSupportedRealProduct_continuous
            (Ω := complexFibreLineFrameTarget 𝔛 j) hη.continuous hηs
            (complexFibreLineScalarEnergyDensity_continuousOn 𝔛 A H f j)).integrable_of_hasCompactSupport
            hηc.mul_right
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (integral_cutoff_mul_dbarDensity_le P H f j hη hηc hηs hη01)
          (integral_cutoff_mul_scalarDensity_le P A H f j hη hηc hηs hη01))
        (inv_pos.mpr hc).le

end ArithCoh.Jorgenson.Gluing.NeckTrace
