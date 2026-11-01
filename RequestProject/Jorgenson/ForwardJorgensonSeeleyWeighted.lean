module

public import RequestProject.Archimedean.ComplexFibreIntegratedHeatTraceAsymptotic
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatDiagonalTrace
public import RequestProject.Archimedean.ComplexFibrePartitionHeatTraceCoefficients

/-!
# Seeley's weighted heat-trace expansion on the actual complex fibre

This is the Seeley input to Jorgenson's Proposition 1.1 (Polyakov), see
`RequestProject/Jorgenson/ForwardJorgensonPolyakov.lean`.

Setting: the actual surface `X_σ` (`ComplexRationalPoint C σ`), realised through
the finite frame partition `P` as the disjoint union of chart planes
`P.frames × ℂ` with the counted measure `finiteChartPlaneMeasure`, the smooth area
density `A` (chart weights `A.weight i`), the smooth line-metric coefficient `H`,
and the literal corrected heat kernel `Hcorr` whose diagonal integral is the
spectral heat trace `∑' e^{-t λ}` of the actual integrated Laplacian
(`complexFibreIntegratedHeatReal_spectral_sum_chart_diagonal`).

Main results.

* `exists_complexFibreDiskGlobalWeightedTrace_of_norm_le_one`,
  `exists_complexFibreDiskGlobalWeightedTrace_test`: the disk-localised weighted
  trace for arbitrary real test weights on the small disk (the original lemma
  needed values in `[0,1]`).
* `exists_complexFibreChartWeightedTraceAsymptotic`: on one chart, for a weight
  `φ` smooth on the chart target,
  `∫ φ Hcorr(t,(i,z),(i,z)) dz = model(A_i, H_i, φ ρ_i, t) + O(√t)`.
* `exists_complexFibreWeightedHeatTraceAsymptotic`: summed over the charts,
  `∑_i ∫ φ_i K_t = W_area(φ)/(π t) - W_logA(φ)/(24π) - W_logH(φ)/(8π) + O(√t)`.
* `complexFibreWeightedHeatAreaLogIntegral_eq_curvature`: with the chart Gaussian
  curvature `K_i = -(Δ_eucl log A_i)/(2 A_i)` (`Δ_eucl = ∂²ₓ + ∂²_y`),
  `-W_logA(φ)/(24π) = (1/12π) ∑_i ∫ φ_i ρ_i K_i A_i dz = (1/12π) ∫ φ K dµ`.
* `exists_complexFibreSeeleyWeightedHeatTraceAsymptotic`: the resulting Seeley form
  `∑_i ∫ φ_i K_t = (∫φ dµ)/(π t) + (1/12π) ∫ φ K dµ - W_logH(φ)/(8π) + O(√t)`,
  and `..._of_flat_line` where the line term vanishes (`Δ log H_i = 0`).

Normalisation: the leading term is `Area/(π t)`, so the eigenvalues
`complexFibreIntegratedResolventBasisLaplacianEigenvalue` are those of
`¼ Δ_geo` (`Δ_geo = -(1/A)(∂²ₓ+∂²_y)` in a chart), i.e. of `∂̄*∂̄` with the
`dz`-normalisation; the constant term `(1/12π)∫φK dµ` is scale invariant and agrees
with the geometric `Δ_geo` value (`χ/6` for `φ = 1`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

/-- Scaling of the integrated chart trace model in the weight. -/
theorem chartHeatIntegratedTraceModel_const_mul (A H : ℂ → ℝ) (η : ℂ → ℂ) (c : ℂ) (t : ℝ) :
    chartHeatIntegratedTraceModel A H (fun x => c * η x) t =
      c * chartHeatIntegratedTraceModel A H η t := by
  simp only [chartHeatIntegratedTraceModel, mul_assoc, integral_const_mul]
  ring

/-- A test function times a function smooth on an open set containing its support
is globally smooth. -/
theorem contDiff_mul_of_tsupport_subset_of_contDiffOn {U : Set ℂ} (hU : IsOpen U)
    {a φ : ℂ → ℝ} (ha : ContDiff ℝ ∞ a) (hsupp : tsupport a ⊆ U)
    (hφ : ContDiffOn ℝ ∞ φ U) : ContDiff ℝ ∞ (fun z => a z * φ z) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact ha.contDiffAt.mul (hφ.contDiffAt (hU.mem_nhds hx))
  · have hxa : x ∉ tsupport a := fun h => hx (hsupp h)
    rw [notMem_tsupport_iff_eventuallyEq] at hxa
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hxa] with z hz
    simp [hz]

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance seeleyWeightedPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance seeleyWeightedIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H
local notation "Kloc" => complexFibreCutoffLocalCorrectedKernel C σ hSmooth L P A H
local notation "ρ" => complexFibrePartitionComplexWeightTest C σ hSmooth L P
local notation "τg" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H

/-- The disk-localised weighted trace with the weight only bounded by one in norm
(the original `exists_complexFibreDiskGlobalWeightedTrace` asks for values in `[0,1]`). -/
theorem exists_complexFibreDiskGlobalWeightedTrace_of_norm_le_one
    (i : P.frames) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hchart : closedBall c (2*r) ⊆ complexFibreLineFrameTarget C σ hSmooth L i.val)
    (hreceiving : closedBall c (2*r) ⊆
      tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P i))
    (α : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℝ))
    (hα : ∀ z, ‖α z‖ ≤ 1)
    (η : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℂ))
    (hη : ∀ z, η z = (α z : ℂ) * ρ i z)
    (hηsupport : tsupport (η : ℂ → ℂ) ⊆ tsupport (ρ i : ℂ → ℂ)) :
    ∃ τ > 0, τ ≤ τg ∧ ∃ B ≥ 0, ∀ t > 0, t ≤ τ →
      Integrable (fun x : ℂ => (α x : ℂ) * Hcorr t (i,x) (i,x)) ∧
      ‖(∫ x : ℂ, (α x : ℂ) * Hcorr t (i,x) (i,x)) -
        chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) η t‖ ≤ B * Real.sqrt t := by
  have hinner : ball c r ⊆ complexFibreLineFrameTarget C σ hSmooth L i.val :=
    (ball_subset_ball (by linarith : r ≤ 2*r)).trans (ball_subset_closedBall.trans hchart)
  obtain ⟨ψ,hψ,hψsupport,hflat,Tl,hTl,hTl1,hTlg,hTll,htraces⟩ :=
    exists_complexFibreDiskLocalWeightedTrace C σ hSmooth L P A H i hr hchart hreceiving
  obtain ⟨d₀,hd₀,hflat₀,Cl,hCl,hlocal⟩ := htraces η
  obtain ⟨β,hβ,hβnear,hβdisk,hβglobal,d,hd,hβflat⟩ :=
    exists_complexFibrePartitionHeatSourceCutoff C σ hSmooth L P i hinner η hηsupport ψ hflat
  let αchart := chartHeatRealTestOnLargerOpen hinner α
  let ηchart : 𝓓(complexFibreLineFrameTarget C σ hSmooth L i.val,ℂ) := {
    toFun := η
    contDiff' := η.contDiff
    hasCompactSupport' := η.hasCompactSupport
    tsupport_subset' := η.tsupport_subset.trans hinner }
  have hαnorm : ∀ x, ‖αchart x‖ ≤ 1 := fun x => hα x
  have hβη : ∀ x ∈ tsupport (ηchart : ℂ → ℂ), β x = 1 :=
    fun x hx => hβnear.self_of_nhdsSet x hx
  obtain ⟨Tc,hTc,hTcl,hTcg,Bc,hBc,hcompare⟩ :=
    exists_complexFibreCutoffLocalDiagonalComparison C σ hSmooth L P A H i
      ψ hψ β hβ αchart hαnorm ηchart hη hψsupport hβglobal hβη hd hβflat
  have hB : 0 ≤ Bc * volume.real (tsupport (α : ℂ → ℝ)) + Cl :=
    add_nonneg (mul_nonneg hBc measureReal_nonneg) hCl
  refine ⟨min Tl Tc,lt_min hTl hTc,(min_le_left _ _).trans hTlg,
    Bc * volume.real (tsupport (α : ℂ → ℝ)) + Cl,hB,?_⟩
  intro t ht htT
  have htTl : t ≤ Tl := htT.trans (min_le_left _ _)
  have htTc : t ≤ Tc := htT.trans (min_le_right _ _)
  have htg : t ≤ τg := htTl.trans hTlg
  obtain ⟨hgi,hgm⟩ := hlocal t ht htTl
  have hc := hcompare t ht htTc
  have hfi : Integrable (fun x : ℂ => (α x : ℂ) * Hcorr t (i,x) (i,x)) := by
    have hf := complexFibreFrozenCorrectedCountedKernel_chart_diagonal_integrable
      C σ hSmooth L P A H i ht htg
    refine hf.bdd_mul (c := 1) ?_ ?_
    · exact (Complex.continuous_ofReal.comp α.contDiff.continuous).aestronglyMeasurable
    · exact ae_of_all _ fun x => by
        simpa only [Complex.norm_real] using hα x
  have hdifference :
      ‖(∫ x : ℂ, (α x : ℂ) * Hcorr t (i,x) (i,x)) -
        (∫ x : ℂ, η x * Kloc i ψ t x x)‖ ≤
        (Bc * volume.real (tsupport (α : ℂ → ℝ))) * Real.sqrt t :=
    norm_integral_sub_le_sqrt_of_finite_support volume hfi hgi α.hasCompactSupport.measure_lt_top
      (fun x hx => sub_eq_zero.mp (hc.2 x hx)) (fun x _ => hc.1 x)
  refine ⟨hfi,?_⟩
  calc
    _ ≤ ‖(∫ x : ℂ, (α x : ℂ) * Hcorr t (i,x) (i,x)) -
          (∫ x : ℂ, η x * Kloc i ψ t x x)‖ +
        ‖(∫ x : ℂ, η x * Kloc i ψ t x x) -
          chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) η t‖ := by
      simpa only [dist_eq_norm] using dist_triangle
        (∫ x : ℂ, (α x : ℂ) * Hcorr t (i,x) (i,x))
        (∫ x : ℂ, η x * Kloc i ψ t x x)
        (chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) η t)
    _ ≤ (Bc * volume.real (tsupport (α : ℂ → ℝ))) * Real.sqrt t + Cl * Real.sqrt t :=
      add_le_add hdifference hgm
    _ = (Bc * volume.real (tsupport (α : ℂ → ℝ)) + Cl) * Real.sqrt t := by ring

/-- The disk-localised weighted trace for an arbitrary real test weight on the small
disk: no sign or size condition is needed (rescale to norm at most one). -/
theorem exists_complexFibreDiskGlobalWeightedTrace_test
    (i : P.frames) {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hchart : closedBall c (2*r) ⊆ complexFibreLineFrameTarget C σ hSmooth L i.val)
    (hreceiving : closedBall c (2*r) ⊆
      tsupport (complexFibrePartitionTargetCutoff C σ hSmooth L P i))
    (α : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℝ))
    (η : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℂ))
    (hη : ∀ z, η z = (α z : ℂ) * ρ i z)
    (hηsupport : tsupport (η : ℂ → ℂ) ⊆ tsupport (ρ i : ℂ → ℂ)) :
    ∃ τ > 0, τ ≤ τg ∧ ∃ B ≥ 0, ∀ t > 0, t ≤ τ →
      Integrable (fun x : ℂ => (α x : ℂ) * Hcorr t (i,x) (i,x)) ∧
      ‖(∫ x : ℂ, (α x : ℂ) * Hcorr t (i,x) (i,x)) -
        chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) η t‖ ≤ B * Real.sqrt t := by
  obtain ⟨M,hM⟩ := α.contDiff.continuous.bounded_above_of_compact_support α.hasCompactSupport
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set k : ℝ := M + 1 with hk
  have hkpos : 0 < k := by linarith
  let α' : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℝ) := {
    toFun := fun z => k⁻¹ * α z
    contDiff' := contDiff_const.mul α.contDiff
    hasCompactSupport' := α.hasCompactSupport.mul_left
    tsupport_subset' := (tsupport_mul_subset_right).trans α.tsupport_subset }
  let η' : 𝓓((⟨ball c r,isOpen_ball⟩ : Opens ℂ),ℂ) := {
    toFun := fun z => ((k⁻¹ : ℝ) : ℂ) * η z
    contDiff' := contDiff_const.mul η.contDiff
    hasCompactSupport' := η.hasCompactSupport.mul_left
    tsupport_subset' := (tsupport_mul_subset_right).trans η.tsupport_subset }
  have hα' : ∀ z, ‖α' z‖ ≤ 1 := by
    intro z
    change ‖k⁻¹ * α z‖ ≤ 1
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hkpos), inv_mul_le_iff₀ hkpos]
    linarith [hM z]
  have hη' : ∀ z, η' z = (α' z : ℂ) * ρ i z := by
    intro z
    change ((k⁻¹ : ℝ) : ℂ) * η z = ((k⁻¹ * α z : ℝ) : ℂ) * ρ i z
    rw [hη z]; push_cast; ring
  have hη'support : tsupport (η' : ℂ → ℂ) ⊆ tsupport (ρ i : ℂ → ℂ) :=
    (tsupport_mul_subset_right).trans hηsupport
  obtain ⟨τ,hτ,hτg,B,hB,htrace⟩ := exists_complexFibreDiskGlobalWeightedTrace_of_norm_le_one
    C σ hSmooth L P A H i hr hchart hreceiving α' hα' η' hη' hη'support
  refine ⟨τ,hτ,hτg,k * B,mul_nonneg hkpos.le hB,?_⟩
  intro t ht htτ
  obtain ⟨hint,hest⟩ := htrace t ht htτ
  have hfun : (fun x : ℂ => (α x : ℂ) * Hcorr t (i,x) (i,x)) =
      fun x => (k : ℂ) * ((α' x : ℂ) * Hcorr t (i,x) (i,x)) := by
    funext x
    change (α x : ℂ) * _ = (k : ℂ) * (((k⁻¹ * α x : ℝ) : ℂ) * _)
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hkpos.ne'
    push_cast
    field_simp
  have hmodel : chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) η t =
      (k : ℂ) * chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) η' t := by
    rw [← chartHeatIntegratedTraceModel_const_mul]
    congr 1
    funext x
    change η x = (k : ℂ) * (((k⁻¹ : ℝ) : ℂ) * η x)
    have hk0 : (k : ℂ) ≠ 0 := by exact_mod_cast hkpos.ne'
    push_cast
    field_simp
  refine ⟨?_,?_⟩
  · rw [hfun]; exact hint.const_mul _
  · rw [hfun, integral_const_mul, hmodel, ← mul_sub, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hkpos, mul_assoc]
    exact mul_le_mul_of_nonneg_left hest hkpos.le

/-- One chart: the weighted diagonal integral for a weight smooth on the chart target. -/
theorem exists_complexFibreChartWeightedTraceAsymptotic (i : P.frames) (φ : ℂ → ℝ)
    (hφ : ContDiffOn ℝ ∞ φ (complexFibreLineFrameTarget C σ hSmooth L i.val)) :
    ∃ τ > 0, τ ≤ τg ∧ ∃ B ≥ 0, ∀ t > 0, t ≤ τ →
      Integrable (fun x : ℂ => (φ x : ℂ) * Hcorr t (i,x) (i,x)) ∧
      ‖(∫ x : ℂ, (φ x : ℂ) * Hcorr t (i,x) (i,x)) -
        chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val)
          (fun z => (φ z : ℂ) * ρ i z) t‖ ≤ B * Real.sqrt t := by
  classical
  obtain ⟨r,J,hr,α,hα,hαsum,η,hη,hηsupport,hηcutoff,hηsum⟩ :=
    exists_complexFibrePartitionHeatDiskMultipliers C σ hSmooth L P i
  have hinner (j : J) : ball (j.val.val) (r j.val) ⊆
      complexFibreLineFrameTarget C σ hSmooth L i.val :=
    (ball_subset_ball (by linarith [(hr j.val).1] : r j.val ≤ 2 * r j.val)).trans
      (ball_subset_closedBall.trans (hr j.val).2.1)
  let αφ : ∀ j : J, 𝓓((⟨ball (j.val.val) (r j.val),isOpen_ball⟩ : Opens ℂ),ℝ) := fun j => {
    toFun := fun z => α j z * φ z
    contDiff' := contDiff_mul_of_tsupport_subset_of_contDiffOn
      (complexFibreLineFrameTarget C σ hSmooth L i.val).isOpen (α j).contDiff
      ((α j).tsupport_subset.trans (hinner j)) hφ
    hasCompactSupport' := (α j).hasCompactSupport.mul_right
    tsupport_subset' := tsupport_mul_subset_left.trans (α j).tsupport_subset }
  let ηφ : ∀ j : J, 𝓓((⟨ball (j.val.val) (r j.val),isOpen_ball⟩ : Opens ℂ),ℂ) := fun j => {
    toFun := fun z => (φ z : ℂ) * η j z
    contDiff' := by
      have h := Complex.ofRealCLM.contDiff.comp (αφ j).contDiff
      have heq : (fun z => (φ z : ℂ) * η j z) =
          fun z => (Complex.ofRealCLM ∘ (αφ j)) z * ρ i z := by
        funext z
        change (φ z : ℂ) * η j z = ((α j z * φ z : ℝ) : ℂ) * ρ i z
        rw [hη j z]; push_cast; ring
      rw [heq]
      exact h.mul (ρ i).contDiff
    hasCompactSupport' := (η j).hasCompactSupport.mul_left
    tsupport_subset' := (tsupport_mul_subset_right).trans (η j).tsupport_subset }
  have hηφ (j : J) (z : ℂ) : ηφ j z = (αφ j z : ℂ) * ρ i z := by
    change (φ z : ℂ) * η j z = ((α j z * φ z : ℝ) : ℂ) * ρ i z
    rw [hη j z]; push_cast; ring
  have hηφsupport (j : J) : tsupport (ηφ j : ℂ → ℂ) ⊆ tsupport (ρ i : ℂ → ℂ) :=
    (tsupport_mul_subset_right).trans (hηsupport j)
  have hdisks (j : J) := exists_complexFibreDiskGlobalWeightedTrace_test C σ hSmooth L P A H i
      (hr j.val).1 (hr j.val).2.1 (hr j.val).2.2 (αφ j) (ηφ j) (hηφ j) (hηφsupport j)
  choose T hT hTg B hB htrace using hdisks
  obtain ⟨T₀,hT₀,hT₀le⟩ := exists_pos_le_finite_trace_times T hT
  refine ⟨min T₀ τg,lt_min hT₀ (complexFibreFrozenResidualResolventTime_pos C σ hSmooth L P A H),
    min_le_right _ _,∑ j, B j,Finset.sum_nonneg (fun j _ => hB j),?_⟩
  intro t ht htT
  have htj (j : J) : t ≤ T j := (htT.trans (min_le_left _ _)).trans (hT₀le j)
  have hpoint (z : ℂ) : (φ z : ℂ) * Hcorr t (i,z) (i,z) =
      ∑ j, (αφ j z : ℂ) * Hcorr t (i,z) (i,z) := by
    have hm := complexFibreFrozenCorrectedCountedKernel_partition_multipliers
      C σ hSmooth L P A H i (fun j => α j) hαsum t z (i,z)
    conv_lhs => rw [hm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (φ z : ℂ) * ((α j z : ℂ) * _) = ((α j z * φ z : ℝ) : ℂ) * _
    push_cast; ring
  have hint (j : J) := (htrace j t ht (htj j)).1
  have hfi : Integrable (fun x : ℂ => (φ x : ℂ) * Hcorr t (i,x) (i,x)) := by
    have h := integrable_finset_sum (Finset.univ : Finset J) (fun j _ => hint j)
    refine h.congr (ae_of_all _ fun z => ?_)
    exact (hpoint z).symm
  have hsplit : (∫ x : ℂ, (φ x : ℂ) * Hcorr t (i,x) (i,x)) =
      ∑ j, ∫ x : ℂ, (αφ j x : ℂ) * Hcorr t (i,x) (i,x) := by
    rw [← integral_finset_sum _ (fun j _ => hint j)]
    exact integral_congr_ae (ae_of_all _ hpoint)
  have hsumη : ∀ z, (∑ j, ηφ j z) = (φ z : ℂ) * ρ i z := by
    intro z
    change (∑ j, (φ z : ℂ) * η j z) = _
    rw [← Finset.mul_sum, hηsum z]
  have hmodel := chartHeatIntegratedTraceModel_finite_refinement
    (A.smooth i.val) (H.smooth i.val) (A.positive i.val) (H.positive i.val)
    (fun j : J => (ηφ j : ℂ → ℂ)) (fun z => (φ z : ℂ) * ρ i z)
    (fun j => (ηφ j).contDiff.continuous) (fun j => (ηφ j).hasCompactSupport)
    (fun j => (ηφ j).tsupport_subset.trans (hinner j)) hsumη t
  have he := norm_finite_trace_error_le
    (fun j : J => ∫ x : ℂ, (αφ j x : ℂ) * Hcorr t (i,x) (i,x))
    (fun j : J => chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) (ηφ j) t)
    (fun j : J => chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val) (ηφ j) t)
    B (fun _ => 0) t (fun j => (htrace j t ht (htj j)).2) (fun _ => by simp)
  simp only [add_zero] at he
  rw [← hsplit, hmodel] at he
  exact ⟨hfi, he⟩

/-! ### Weighted coefficients on the whole fibre -/

/-- `∫ φ dµ`: the counted area integral of a chart-plane weight family. -/
def complexFibreWeightedHeatAreaIntegral (φ : P.frames → ℂ → ℝ) : ℂ :=
  ∑ i : P.frames, ∫ z : ℂ, ((φ i z : ℂ) * ρ i z) * (A.weight i.val z : ℂ)

/-- The weighted area-logarithm coefficient `∑_i ∫ φ_i ρ_i Δ_eucl log A_i`. -/
def complexFibreWeightedHeatAreaLogIntegral (φ : P.frames → ℂ → ℝ) : ℂ :=
  ∑ i : P.frames, ∫ z : ℂ, ((φ i z : ℂ) * ρ i z) *
    (chartHeatMetricJetLaplacian (fun w => Real.log (A.weight i.val w)) z : ℂ)

/-- The weighted line-metric coefficient `∑_i ∫ φ_i ρ_i Δ_eucl log H_i`. -/
def complexFibreWeightedHeatLineLogIntegral (φ : P.frames → ℂ → ℝ) : ℂ :=
  ∑ i : P.frames, ∫ z : ℂ, ((φ i z : ℂ) * ρ i z) *
    (chartHeatMetricJetLaplacian (fun w => Real.log (H.weight i.val w)) z : ℂ)

theorem complexFibreWeightedHeatAreaIntegral_one :
    complexFibreWeightedHeatAreaIntegral C σ hSmooth L P A (fun _ _ => 1) =
      complexFibrePartitionHeatAreaIntegral C σ hSmooth L P A := by
  simp [complexFibreWeightedHeatAreaIntegral, complexFibrePartitionHeatAreaIntegral]

theorem complexFibreWeightedHeatAreaLogIntegral_one :
    complexFibreWeightedHeatAreaLogIntegral C σ hSmooth L P A (fun _ _ => 1) =
      complexFibrePartitionHeatAreaLogIntegral C σ hSmooth L P A := by
  simp [complexFibreWeightedHeatAreaLogIntegral, complexFibrePartitionHeatAreaLogIntegral]

theorem complexFibreWeightedHeatLineLogIntegral_one :
    complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H (fun _ _ => 1) =
      complexFibrePartitionHeatLineLogIntegral C σ hSmooth L P H := by
  simp [complexFibreWeightedHeatLineLogIntegral, complexFibrePartitionHeatLineLogIntegral]

/-- Seeley's weighted small-time expansion on the actual fibre, in chart-sum form:
for weights `φ i` smooth on the frame targets,
`∑_i ∫ φ_i(z) K_t((i,z),(i,z)) dz
   = ∫φ dµ/(π t) - W_logA(φ)/(24π) - W_logH(φ)/(8π) + O(√t)`. -/
theorem exists_complexFibreWeightedHeatTraceAsymptotic (φ : P.frames → ℂ → ℝ)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) (complexFibreLineFrameTarget C σ hSmooth L i.val)) :
    ∃ τ > 0, τ ≤ τg ∧ ∃ B ≥ 0, ∀ t > 0, t ≤ τ →
      (∀ i, Integrable (fun z : ℂ => (φ i z : ℂ) * Hcorr t (i,z) (i,z))) ∧
      ‖(∑ i : P.frames, ∫ z : ℂ, (φ i z : ℂ) * Hcorr t (i,z) (i,z)) -
        (complexFibreWeightedHeatAreaIntegral C σ hSmooth L P A φ / ((Real.pi*t : ℝ) : ℂ) -
          complexFibreWeightedHeatAreaLogIntegral C σ hSmooth L P A φ / ((24*Real.pi : ℝ) : ℂ) -
          complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H φ / ((8*Real.pi : ℝ) : ℂ))‖ ≤
        B * Real.sqrt t := by
  classical
  have hcharts (i : P.frames) :=
    exists_complexFibreChartWeightedTraceAsymptotic C σ hSmooth L P A H i (φ i) (hφ i)
  choose T hT hTg B hB htrace using hcharts
  obtain ⟨T₀,hT₀,hT₀le⟩ := exists_pos_le_finite_trace_times T hT
  refine ⟨min T₀ τg,lt_min hT₀ (complexFibreFrozenResidualResolventTime_pos C σ hSmooth L P A H),
    min_le_right _ _,∑ i, B i,Finset.sum_nonneg (fun i _ => hB i),?_⟩
  intro t ht htT
  have hti (i : P.frames) : t ≤ T i := (htT.trans (min_le_left _ _)).trans (hT₀le i)
  have he := norm_finite_trace_error_le
    (fun i : P.frames => ∫ z : ℂ, (φ i z : ℂ) * Hcorr t (i,z) (i,z))
    (fun i : P.frames => chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val)
      (fun z => (φ i z : ℂ) * ρ i z) t)
    (fun i : P.frames => chartHeatIntegratedTraceModel (A.weight i.val) (H.weight i.val)
      (fun z => (φ i z : ℂ) * ρ i z) t)
    B (fun _ => 0) t (fun i => (htrace i t ht (hti i)).2) (fun _ => by simp)
  simp only [add_zero] at he
  refine ⟨fun i => (htrace i t ht (hti i)).1, ?_⟩
  simpa only [chartHeatIntegratedTraceModel,Finset.sum_sub_distrib,← Finset.sum_div,
    complexFibreWeightedHeatAreaIntegral,complexFibreWeightedHeatAreaLogIntegral,
    complexFibreWeightedHeatLineLogIntegral] using he

/-- On a finite disjoint union of planes, slice-wise integrability gives integrability. -/
theorem integrable_finiteChartPlaneMeasure_of_slices {ι : Type*} [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (f : ι × ℂ → ℂ)
    (hf : ∀ i, Integrable (fun z : ℂ => f (i,z))) :
    Integrable f (finiteChartPlaneMeasure ι) := by
  classical
  have hterm (i : ι) : Integrable
      (fun p : ι × ℂ => (fun j : ι => if j = i then (1 : ℂ) else 0) p.1 * f (i, p.2))
      (finiteChartPlaneMeasure ι) := by
    unfold finiteChartPlaneMeasure
    exact (Integrable.of_finite (μ := (Measure.count : Measure ι))
      (f := fun j : ι => if j = i then (1 : ℂ) else 0)).mul_prod (hf i)
  have hsum := integrable_finset_sum (Finset.univ : Finset ι) (fun i _ => hterm i)
  refine hsum.congr (ae_of_all _ fun p => ?_)
  rcases p with ⟨j, z⟩
  simp

/-- The same expansion written as the weighted diagonal integral `∫ φ(x) K_t(x,x) dµ₀(x)`
over the finite chart-plane measure on which the literal kernel lives. -/
theorem exists_complexFibreWeightedHeatTraceAsymptotic_measure (φ : P.frames → ℂ → ℝ)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) (complexFibreLineFrameTarget C σ hSmooth L i.val)) :
    ∃ τ > 0, τ ≤ τg ∧ ∃ B ≥ 0, ∀ t > 0, t ≤ τ →
      Integrable (fun x : P.frames × ℂ => (φ x.1 x.2 : ℂ) * Hcorr t x x)
        (finiteChartPlaneMeasure P.frames) ∧
      ‖(∫ x, (φ x.1 x.2 : ℂ) * Hcorr t x x ∂finiteChartPlaneMeasure P.frames) -
        (complexFibreWeightedHeatAreaIntegral C σ hSmooth L P A φ / ((Real.pi*t : ℝ) : ℂ) -
          complexFibreWeightedHeatAreaLogIntegral C σ hSmooth L P A φ / ((24*Real.pi : ℝ) : ℂ) -
          complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H φ / ((8*Real.pi : ℝ) : ℂ))‖ ≤
        B * Real.sqrt t := by
  obtain ⟨τ,hτ,hτg,B,hB,h⟩ := exists_complexFibreWeightedHeatTraceAsymptotic C σ hSmooth L P A H φ hφ
  refine ⟨τ,hτ,hτg,B,hB,fun t ht htτ => ?_⟩
  obtain ⟨hi,he⟩ := h t ht htτ
  have hint := integrable_finiteChartPlaneMeasure_of_slices
    (fun x : P.frames × ℂ => (φ x.1 x.2 : ℂ) * Hcorr t x x) hi
  refine ⟨hint, ?_⟩
  rw [integral_finiteChartPlaneMeasure _ _ hint]
  exact he

/-! ### Curvature identification of the constant term -/

/-- The Gaussian curvature of the area density in the chart `i`:
`K_i = -(Δ_eucl log A_i)/(2 A_i)`, `Δ_eucl = ∂²ₓ + ∂²_y` (`chartHeatMetricJetLaplacian`). -/
def complexFibreChartGaussianCurvature (i : P.frames) (z : ℂ) : ℝ :=
  -(chartHeatMetricJetLaplacian (fun w => Real.log (A.weight i.val w)) z) /
    (2 * A.weight i.val z)

/-- `∫ φ K dµ = ∑_i ∫ φ_i ρ_i K_i A_i dz`. -/
def complexFibreWeightedCurvatureIntegral (φ : P.frames → ℂ → ℝ) : ℂ :=
  ∑ i : P.frames, ∫ z : ℂ, ((φ i z : ℂ) * ρ i z) *
    ((complexFibreChartGaussianCurvature C σ hSmooth L P A i z * A.weight i.val z : ℝ) : ℂ)

theorem complexFibreWeightedHeatAreaLogIntegral_eq_curvature (φ : P.frames → ℂ → ℝ) :
    complexFibreWeightedHeatAreaLogIntegral C σ hSmooth L P A φ =
      -2 * complexFibreWeightedCurvatureIntegral C σ hSmooth L P A φ := by
  unfold complexFibreWeightedHeatAreaLogIntegral complexFibreWeightedCurvatureIntegral
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : ρ i z = 0
  · simp [hz]
  · have hzt : z ∈ (complexFibreLineFrameTarget C σ hSmooth L i.val : Set ℂ) :=
      (ρ i).tsupport_subset (subset_tsupport _ hz)
    have hA := (A.positive i.val z hzt).ne'
    have hA' : (A.weight i.val z : ℂ) ≠ 0 := by exact_mod_cast hA
    simp only [complexFibreChartGaussianCurvature]
    push_cast
    field_simp

/-- The constant term in curvature form:
`-W_logA(φ)/(24π) = (1/12π) ∫ φ K dµ`. -/
theorem complexFibreWeightedHeatAreaLog_constant_eq_curvature (φ : P.frames → ℂ → ℝ) :
    -(complexFibreWeightedHeatAreaLogIntegral C σ hSmooth L P A φ / ((24*Real.pi : ℝ) : ℂ)) =
      complexFibreWeightedCurvatureIntegral C σ hSmooth L P A φ / ((12*Real.pi : ℝ) : ℂ) := by
  rw [complexFibreWeightedHeatAreaLogIntegral_eq_curvature]
  have hπ : ((Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp
  ring

/-- Seeley's theorem on the actual fibre (weighted, curvature form):
`∑_i ∫ φ_i K_t = (∫φ dµ)/(π t) + (1/12π) ∫ φ K dµ - W_logH(φ)/(8π) + O(√t)`. -/
theorem exists_complexFibreSeeleyWeightedHeatTraceAsymptotic (φ : P.frames → ℂ → ℝ)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) (complexFibreLineFrameTarget C σ hSmooth L i.val)) :
    ∃ τ > 0, τ ≤ τg ∧ ∃ B ≥ 0, ∀ t > 0, t ≤ τ →
      ‖(∫ x, (φ x.1 x.2 : ℂ) * Hcorr t x x ∂finiteChartPlaneMeasure P.frames) -
        (complexFibreWeightedHeatAreaIntegral C σ hSmooth L P A φ / ((Real.pi*t : ℝ) : ℂ) +
          complexFibreWeightedCurvatureIntegral C σ hSmooth L P A φ / ((12*Real.pi : ℝ) : ℂ) -
          complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H φ / ((8*Real.pi : ℝ) : ℂ))‖ ≤
        B * Real.sqrt t := by
  obtain ⟨τ,hτ,hτg,B,hB,h⟩ :=
    exists_complexFibreWeightedHeatTraceAsymptotic_measure C σ hSmooth L P A H φ hφ
  refine ⟨τ,hτ,hτg,B,hB,fun t ht htτ => ?_⟩
  have he := (h t ht htτ).2
  rw [← complexFibreWeightedHeatAreaLog_constant_eq_curvature]
  convert he using 3

/-- If the line metric is flat in every chart (`Δ log H_i = 0`, e.g. `L = O` with the
unit metric), the line term vanishes. -/
theorem complexFibreWeightedHeatLineLogIntegral_eq_zero_of_flat (φ : P.frames → ℂ → ℝ)
    (hflat : ∀ i : P.frames, ∀ z ∈ (complexFibreLineFrameTarget C σ hSmooth L i.val : Set ℂ),
      chartHeatMetricJetLaplacian (fun w => Real.log (H.weight i.val w)) z = 0) :
    complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H φ = 0 := by
  unfold complexFibreWeightedHeatLineLogIntegral
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← integral_zero ℂ ℂ]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : ρ i z = 0
  · simp [hz]
  · have hzt : z ∈ (complexFibreLineFrameTarget C σ hSmooth L i.val : Set ℂ) :=
      (ρ i).tsupport_subset (subset_tsupport _ hz)
    simp [hflat i z hzt]

/-- Seeley's coefficient for the scalar operator with a flat line metric:
`∫ φ(x) K_t(x,x) dµ₀ = (∫φ dµ)/(π t) + (1/12π) ∫ φ K dµ + O(√t)`. -/
theorem exists_complexFibreSeeleyWeightedHeatTraceAsymptotic_of_flat_line
    (φ : P.frames → ℂ → ℝ)
    (hφ : ∀ i, ContDiffOn ℝ ∞ (φ i) (complexFibreLineFrameTarget C σ hSmooth L i.val))
    (hflat : ∀ i : P.frames, ∀ z ∈ (complexFibreLineFrameTarget C σ hSmooth L i.val : Set ℂ),
      chartHeatMetricJetLaplacian (fun w => Real.log (H.weight i.val w)) z = 0) :
    ∃ τ > 0, τ ≤ τg ∧ ∃ B ≥ 0, ∀ t > 0, t ≤ τ →
      ‖(∫ x, (φ x.1 x.2 : ℂ) * Hcorr t x x ∂finiteChartPlaneMeasure P.frames) -
        (complexFibreWeightedHeatAreaIntegral C σ hSmooth L P A φ / ((Real.pi*t : ℝ) : ℂ) +
          complexFibreWeightedCurvatureIntegral C σ hSmooth L P A φ / ((12*Real.pi : ℝ) : ℂ))‖ ≤
        B * Real.sqrt t := by
  obtain ⟨τ,hτ,hτg,B,hB,h⟩ :=
    exists_complexFibreSeeleyWeightedHeatTraceAsymptotic C σ hSmooth L P A H φ hφ
  refine ⟨τ,hτ,hτg,B,hB,fun t ht htτ => ?_⟩
  have he := h t ht htτ
  rwa [complexFibreWeightedHeatLineLogIntegral_eq_zero_of_flat C σ hSmooth L P H φ hflat,
    zero_div, sub_zero] at he

end ArithCoh.Archimedean
