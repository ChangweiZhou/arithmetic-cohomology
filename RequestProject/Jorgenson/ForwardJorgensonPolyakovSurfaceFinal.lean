module

public import RequestProject.Jorgenson.ForwardJorgensonPolyakovSurfaceV
public import RequestProject.Archimedean.ComplexFibreScalarPositiveKernel
public import RequestProject.Archimedean.ComplexFibreScalarAreaMeanZero
public import RequestProject.Archimedean.ComplexFibreGlobalAreaPositive

/-!
# Polyakov on `X_σ`: the scalar case

* (A) `uniformSeeley_of_uniform_remainder`: `UniformSeeley` reduces to the weighted Seeley
  expansion with remainder constants `(τ, B)` uniform over `u ∈ [0,1]`. The repo's Seeley
  constants are produced by `Classical.choose` along the frozen-parametrix chain
  (`complexFibreFrozenResidualEnvelopeConstant`, `exists_complexFibreChartDiagonalTraceAsymptotic`,
  ...), so this uniformity is not proved here.
* (B) For `L = O` with `complexFibreCanonicalUnitMetric`: the zero-mode space is `ℂ · 1`
  (`complexFibreZeroModeSpace_scalar`, via the repo's weak-to-smooth regularity and
  holomorphic-constants theorems, under preconnectedness of `X_σ`), `‖ι_u 1‖² = vol(A_u)`, and the
  unit metric is flat (`complexFibreCanonicalUnitMetric_flat`). Hence `polyakov_scalar`.
-/

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped InnerProductSpace Topology ContDiff

namespace ArithCoh.Archimedean

set_option synthInstance.maxHeartbeats 400000

variable {K : Type} [Field K] [NumberField K]
  {C : ArithCoh.Curves.ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : AlgebraicGeometry.SmoothOfRelativeDimension 1 (genericFibreMap C)}

local instance polyakovFinalPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance polyakovFinalPointMeasurableSpace : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance polyakovFinalPointBorelSpace : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

/-! ### (A) Reduction of `UniformSeeley` to uniform Seeley remainder constants -/

section Reduction

variable {L : C.X.Modules} (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

/-- `UniformSeeley` follows from a weighted Seeley expansion whose remainder constants
`(τ, B)` are uniform over the conformal family `u ∈ [0,1]`. -/
theorem ComplexFibreSmoothWeight.uniformSeeley_of_uniform_remainder
    (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (h : ∃ τ > 0, ∃ B : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, 0 < t → t ≤ τ →
      |W.weightedHeat P A H t u - W.areaCoeff P A u / t - W.constCoeff P A H u| ≤
        B * Real.sqrt t) :
    W.UniformSeeley P A H := by
  obtain ⟨τ, hτ, B, hB⟩ := h
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (W.continuous_constCoeff P A H).continuousOn
  refine ⟨|B| * Real.sqrt τ + M, τ, hτ, fun u hu t ht htτ => ?_⟩
  have h1 := hB u hu t ht htτ
  have h2 := hM u hu
  rw [Real.norm_eq_abs] at h2
  have h3 : B * Real.sqrt t ≤ |B| * Real.sqrt τ :=
    (mul_le_mul_of_nonneg_right (le_abs_self B) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htτ) (abs_nonneg B))
  calc |W.weightedHeat P A H t u - W.areaCoeff P A u / t|
      = |(W.weightedHeat P A H t u - W.areaCoeff P A u / t - W.constCoeff P A H u) +
          W.constCoeff P A H u| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (by linarith)

end Reduction

/-! ### (B) The scalar case `L = O`, canonical unit metric -/

section Scalar

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Hc" => complexFibreCanonicalUnitMetric C σ hSmooth

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- The constant section `1` in the line completion `E_A` of `(O, unit metric)`. -/
def complexFibreScalarOne : ComplexFibreLineL2 C σ hSmooth O P A Hc :=
  (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A).symm
    (complexFibreScalarAreaL2Constants C σ hSmooth P A 1)

theorem complexFibreScalarOne_eq :
    complexFibreScalarOne P A = complexFibreLineL2Embedding C σ hSmooth O P A Hc
      ((complexFibreLineEnergySectionEquiv C σ hSmooth O P A Hc).symm
        (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth
          (complexFibreSmoothScalarConstant C σ hSmooth 1))) := by
  change (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A).symm
    (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A (complexFibreSmoothScalarConstant C σ hSmooth 1)) = _
  rw [← complexFibreUnitLineScalarAreaL2Equiv_scalar, LinearIsometryEquiv.symm_apply_apply]

/-- `‖1‖²_{E_A} = vol(A)`. -/
theorem complexFibreScalarOne_norm_sq :
    ‖complexFibreScalarOne P A‖ ^ 2 =
      (complexFibreGlobalAreaMeasure C σ hSmooth O P A).real univ := by
  rw [complexFibreScalarOne, LinearIsometryEquiv.norm_map, ← inner_self_eq_norm_sq (𝕜 := ℂ),
    complexFibreScalarAreaL2Constants_inner]
  rw [integral_congr_ae (complexFibreScalarAreaL2Constants_ae C σ hSmooth P A 1), integral_const]
  simp

theorem complexFibreScalarOne_ne_zero [Nonempty (ComplexRationalPoint C σ)] :
    complexFibreScalarOne P A ≠ 0 := by
  intro h
  have := complexFibreScalarOne_norm_sq P A
  rw [h, norm_zero] at this
  have hp := complexFibreGlobalAreaMeasure_real_univ_pos_of_nonempty C σ hSmooth O P A
  simp at this
  linarith

set_option maxHeartbeats 2000000 in
/-- **The zero modes of the scalar Laplacian are the constants**: on a preconnected `X_σ`,
`J(ker D) = ℂ · 1`. -/
theorem complexFibreZeroModeSpace_scalar
    (hConn : PreconnectedSpace (ComplexRationalPoint C σ)) :
    complexFibreZeroModeSpace P Hc A = ℂ ∙ complexFibreScalarOne P A := by
  have hconst : ∀ c : ℂ, complexFibreScalarAreaL2Constants C σ hSmooth P A c =
      c • complexFibreScalarAreaL2Constants C σ hSmooth P A 1 := fun c => by
    rw [← map_smul, smul_eq_mul, mul_one]
  ext x
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hg' : complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A Hc g = 0 :=
      LinearMap.mem_ker.mp hg
    have hmem : (complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A Hc g, 0) ∈
        (complexFibreIntegratedDbarOperator C σ hSmooth O P A Hc).graph := by
      rw [complexFibreIntegratedDbarOperator_graph, ← hg']
      exact g.2
    have hT : (complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A
        (complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A Hc g), 0) ∈
        (complexFibreScalarClosedDbar C σ hSmooth P A).graph := by
      rw [complexFibreScalarClosedDbar_graph_unit_iff, LinearIsometryEquiv.symm_apply_apply,
        map_zero]
      exact hmem
    obtain ⟨c, hc⟩ := (complexFibreScalarClosedDbar_graph_zero_iff_constant
      C σ hSmooth P A hConn _).mp hT
    refine ⟨c, ?_⟩
    rw [complexFibreScalarOne, ← LinearIsometryEquiv.map_smul, ← hconst, ← hc,
      LinearIsometryEquiv.symm_apply_apply]
    rfl
  · rintro ⟨c, rfl⟩
    refine Submodule.smul_mem _ c ?_
    have hT := complexFibreScalarAreaL2Constants_mem_dbar_graph C σ hSmooth P A 1
    rw [complexFibreScalarClosedDbar_graph_unit_iff, map_zero,
      complexFibreIntegratedDbarOperator_graph] at hT
    exact ⟨⟨_, hT⟩, LinearMap.mem_ker.mpr rfl, rfl⟩

theorem complexFibreZeroModeSpace_scalar_finrank
    (hConn : ConnectedSpace (ComplexRationalPoint C σ)) :
    Module.finrank ℂ (complexFibreZeroModeSpace P Hc A) = 1 := by
  haveI := hConn.toNonempty
  rw [complexFibreZeroModeSpace_scalar P A hConn.toPreconnectedSpace]
  exact finrank_span_singleton (complexFibreScalarOne_ne_zero P A)

/-- The canonical unit metric is flat: `Δ_eucl log H_i = 0` on every chart target. -/
theorem complexFibreCanonicalUnitMetric_flat
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    chartHeatMetricJetLaplacian (fun w => Real.log ((Hc).weight i w)) z = 0 := by
  set f := complexFibreCanonicalUnitCoefficient C σ hSmooth i
  have hU := (complexFibreLineFrameChart C σ hSmooth O i).open_target
  have hharm := ((complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i) z hz).harmonicAt_log_norm
    (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i z hz)
  have heq : (fun w => Real.log ((Hc).weight i w)) =ᶠ[𝓝 z]
      fun w => (-2) * Real.log ‖f w‖ + (fun _ => (0 : ℝ)) w := by
    filter_upwards [hU.mem_nhds hz] with w hw
    change Real.log (Complex.normSq (f w))⁻¹ = _
    rw [Real.log_inv, Complex.normSq_eq_norm_sq, Real.log_pow]
    push_cast; ring
  rw [chartHeatMetricJetLaplacian_congr heq,
    chartHeatMetricJetLaplacian_smul_add (-2) hharm.1 contDiffAt_const]
  have hlap : chartHeatMetricJetLaplacian (fun w => Real.log ‖f w‖) z = 0 := by
    have h0 := hharm.2.self_of_nhds
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane] at h0
    simpa [iteratedFDeriv_two_apply, chartHeatMetricJetLaplacian] using h0
  have hc : chartHeatMetricJetLaplacian (fun _ : ℂ => (0 : ℝ)) z = 0 := by
    simp [chartHeatMetricJetLaplacian]
  rw [hlap, hc]; ring

/-- `‖ι_u 1‖²_{A_u} = vol(A_u)`. -/
theorem ComplexFibreSmoothWeight.transport_scalarOne_norm_sq
    (W : ComplexFibreSmoothWeight C σ hSmooth O) (u : ℝ) :
    ‖W.conformalTransport P A Hc u (complexFibreScalarOne P A)‖ ^ 2 =
      (complexFibreGlobalAreaMeasure C σ hSmooth O P (W.conformalArea A u)).real univ := by
  rw [complexFibreScalarOne_eq, W.conformalTransport_coe, LinearEquiv.apply_symm_apply,
    ← complexFibreScalarOne_eq, complexFibreScalarOne_norm_sq]

/-- **Polyakov's formula for the scalar Laplacian on `X_σ`.** For `L = O` with its canonical
unit metric, a connected `X_σ`, any smooth weight `Φ` and the `u`-uniform Seeley bound:
`log det Δ_{e^Φ A} - log det Δ_A = log vol(e^Φ A) - log vol(A)
  - (1/12π)(∫ΦK₀dµ₀ - ¼ ∑_i∫Φ_iρ_iΔ_euclΦ_i)`
(`= log vol_1 - log vol_0 - (1/12π)(∫ΦK₀dµ₀ + ¼∫ΦΔ₀Φ dµ₀)` with `Δ₀ = -A⁻¹Δ_eucl ≥ 0`), for the
actual zeta determinants of the operator `∂̄*∂̄` of the repo. -/
theorem ComplexFibreSmoothWeight.polyakov_scalar
    (hConn : ConnectedSpace (ComplexRationalPoint C σ))
    (W : ComplexFibreSmoothWeight C σ hSmooth O) (hU : W.UniformSeeley P A Hc) :
    Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth O P (W.conformalArea A 1) Hc) -
      Real.log (complexFibreIntegratedZetaDeterminant C σ hSmooth O P A Hc) =
      Real.log ((complexFibreGlobalAreaMeasure C σ hSmooth O P (W.conformalArea A 1)).real univ) -
        Real.log ((complexFibreGlobalAreaMeasure C σ hSmooth O P A).real univ) -
        (1 / (12 * Real.pi)) *
          ((complexFibreWeightedCurvatureIntegral C σ hSmooth O P A (W.charts P)).re -
            (W.weightedLaplacianIntegral P (W.charts P)).re / 4) := by
  haveI := hConn.toNonempty
  have h := W.polyakov_surface_scalar P A Hc hU
    (fun i z hz => complexFibreCanonicalUnitMetric_flat i.val z hz)
    (complexFibreZeroModeSpace_scalar_finrank P A hConn)
    (z := complexFibreScalarOne P A)
    (by rw [complexFibreZeroModeSpace_scalar P A hConn.toPreconnectedSpace]
        exact Submodule.mem_span_singleton_self _)
    (complexFibreScalarOne_ne_zero P A)
  rw [h, W.transport_scalarOne_norm_sq, complexFibreScalarOne_norm_sq]

end Scalar

end ArithCoh.Archimedean
