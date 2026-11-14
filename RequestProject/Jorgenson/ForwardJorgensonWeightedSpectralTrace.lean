module

public import RequestProject.Jorgenson.ForwardJorgensonSeeleyWeighted
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatProductSpatialTrace
public import Mathlib.MeasureTheory.Function.Holder

/-!
# The weighted spectral heat trace on the actual complex fibre

Weights: `ComplexFibreSmoothWeight` = a bounded real function `Φ` on the actual surface
`X_σ = ComplexRationalPoint C σ`, smooth in every frame chart (`Φ ∘ chart_i⁻¹` is `C^∞` on the
chart target). Its chart pullbacks (zero off the target) are `W.chart i`, on the counted chart
planes `W.plane`, and as the Seeley chart family `W.charts`.

* `W.sectionMul`: multiplication of actual smooth sections (frame descent preserved);
  `W.l2Mul : E →L[ℂ] E` its bounded extension `M_Φ` to the actual Hilbert completion
  (`‖M_Φ‖ ≤ sup|Φ|`), symmetric (`inner_l2Mul_symm`), with
  `⟨f, M_Φ g⟩ = ∑_i ∫ Φ_i · (pairing density)` on smooth sections (`inner_l2Mul_coe`).
* `W.right_l2Mul`: the finite chart coordinates intertwine `M_Φ` with multiplication by the
  plane weight on `L²(µ₀)` (`W.planeMul`).
* `W.spectral_sum_diagonal`: for `0 < T ≤ τ`,
  `∑_i e^{-Tλ_i} ⟨e_i, M_Φ e_i⟩ = ∫ φ̃(x) Hcorr(T,x,x) dµ₀(x)`, absolutely summable
  (`e_i` = the actual resolvent Hilbert basis, `λ_i` its Laplacian eigenvalues).
* `W.exists_spectral_seeley(_of_flat_line)`: combined with the Seeley file,
  `∑_i e^{-tλ_i}⟨e_i, M_Φ e_i⟩ = (∫Φ dµ)/(πt) + (1/12π)∫ΦK dµ (- W_logH/(8π)) + O(√t)`.
* Conformal family `A_u = e^{uΦ} A` (`W.conformalArea A u`, a genuine area density):
  the Dirichlet form is `A`-independent, the mass form is
  `⟨f,g⟩_{A_u} = ⟨f, M_{e^{uΦ}} g⟩_A` (`conformal_pairing_eq_inner_l2Mul`) and
  `d/du ⟨f,g⟩_{A_u} = ⟨f, M_Φ g⟩_{A_u}` (`conformal_inner_hasDerivAt`).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions InnerProductSpace

namespace ArithCoh.Archimedean


namespace L2SchurKernel

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]

/-- Left multiplication of a Schur kernel by a bounded measurable function. -/
def leftMul (S : L2SchurKernel μ ν) (g : X → ℂ) (hg : Measurable g) (M : ℝ) (hM : 0 ≤ M)
    (hgM : ∀ x, ‖g x‖ ≤ M) : L2SchurKernel μ ν where
  kernel x y := g x * S.kernel x y
  measurable := (hg.comp measurable_fst).mul S.measurable
  rowConstant := M * S.rowConstant
  columnConstant := M * S.columnConstant
  rowConstant_nonneg := mul_nonneg hM S.rowConstant_nonneg
  columnConstant_nonneg := mul_nonneg hM S.columnConstant_nonneg
  row_integrable x := by
    simpa only [norm_mul] using (S.row_integrable x).const_mul ‖g x‖
  column_integrable y := by
    refine Integrable.mono' ((S.column_integrable y).const_mul M) ?_ (ae_of_all _ fun x => ?_)
    · exact (((hg.mul (S.measurable.comp (measurable_id.prodMk measurable_const))).norm)).aestronglyMeasurable
    · rw [norm_norm, norm_mul]
      exact mul_le_mul_of_nonneg_right (hgM x) (norm_nonneg _)
  row_bound x := by
    simp only [norm_mul]
    rw [integral_const_mul]
    exact mul_le_mul (hgM x) (S.row_bound x) (integral_nonneg fun _ => norm_nonneg _) hM
  column_bound y := by
    calc (∫ x, ‖g x * S.kernel x y‖ ∂μ) ≤ ∫ x, M * ‖S.kernel x y‖ ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            ((S.column_integrable y).const_mul M) (ae_of_all _ fun x => ?_)
          change ‖g x * S.kernel x y‖ ≤ M * ‖S.kernel x y‖
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hgM x) (norm_nonneg _)
      _ = M * ∫ x, ‖S.kernel x y‖ ∂μ := integral_const_mul _ _
      _ ≤ M * S.columnConstant := mul_le_mul_of_nonneg_left (S.column_bound y) hM

omit [SFinite μ] [SFinite ν] in
theorem leftMul_kernel (S : L2SchurKernel μ ν) (g : X → ℂ) (hg : Measurable g) (M : ℝ)
    (hM : 0 ≤ M) (hgM : ∀ x, ‖g x‖ ≤ M) (x : X) (y : Y) :
    (S.leftMul g hg M hM hgM).kernel x y = g x * S.kernel x y := rfl

theorem leftMul_operator_ae (S : L2SchurKernel μ ν) (g : X → ℂ) (hg : Measurable g) (M : ℝ)
    (hM : 0 ≤ M) (hgM : ∀ x, ‖g x‖ ≤ M) (f : Lp ℂ 2 ν) :
    ((S.leftMul g hg M hM hgM).operator f : X → ℂ) =ᵐ[μ] fun x => g x * S.operator f x := by
  filter_upwards [(S.leftMul g hg M hM hgM).coeFn_toL2 f, S.coeFn_toL2 f] with x h1 h2
  rw [operator_apply, operator_apply, h1, h2, ← integral_const_mul]
  simp only [leftMul_kernel, mul_assoc]

omit [SFinite μ] [SFinite ν] in
theorem leftMul_memLp (S : L2SchurKernel μ ν) (g : X → ℂ) (hg : Measurable g) (M : ℝ)
    (hM : 0 ≤ M) (hgM : ∀ x, ‖g x‖ ≤ M)
    (hS : MemLp (Function.uncurry S.kernel) 2 (μ.prod ν)) :
    MemLp (Function.uncurry (S.leftMul g hg M hM hgM).kernel) 2 (μ.prod ν) := by
  refine (hS.const_mul (M : ℂ)).of_le
    (S.leftMul g hg M hM hgM).measurable.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  change ‖g z.1 * S.kernel z.1 z.2‖ ≤ ‖(M : ℂ) * S.kernel z.1 z.2‖
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right (hgM _) (norm_nonneg _)

end L2SchurKernel

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance weightedSpectralPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- A bounded real function on the actual surface `X_σ` that is smooth in every frame chart. -/
structure ComplexFibreSmoothWeight where
  fn : ComplexRationalPoint C σ → ℝ
  smooth : ∀ i : ComplexFibreLineFrameChartIndex C σ L,
    ContDiffOn ℝ ∞ (fun z => fn ((complexFibreLineFrameChart C σ hSmooth L i).symm z))
      (complexFibreLineFrameChart C σ hSmooth L i).target
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  abs_le : ∀ p, |fn p| ≤ bound

variable {C σ hSmooth L}

/-- The chart pullback of the weight, extended by zero off the chart target. -/
def ComplexFibreSmoothWeight.chart (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : ℝ := by
  classical
  exact if z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target then
    W.fn ((complexFibreLineFrameChart C σ hSmooth L i).symm z) else 0

theorem ComplexFibreSmoothWeight.chart_of_mem (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) {z : ℂ}
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target) :
    W.chart i z = W.fn ((complexFibreLineFrameChart C σ hSmooth L i).symm z) := by
  classical
  simp [ComplexFibreSmoothWeight.chart, hz]

theorem ComplexFibreSmoothWeight.chart_contDiffOn (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) :
    ContDiffOn ℝ ∞ (W.chart i) (complexFibreLineFrameChart C σ hSmooth L i).target :=
  (W.smooth i).congr fun _ hz => W.chart_of_mem i hz

theorem ComplexFibreSmoothWeight.abs_chart_le (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) : |W.chart i z| ≤ W.bound := by
  classical
  unfold ComplexFibreSmoothWeight.chart
  split_ifs
  · exact W.abs_le _
  · simpa using W.bound_nonneg

theorem ComplexFibreSmoothWeight.chart_measurable (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (i : ComplexFibreLineFrameChartIndex C σ L) : Measurable (W.chart i) := by
  classical
  have hc := (W.smooth i).continuousOn
  have h : W.chart i = (complexFibreLineFrameChart C σ hSmooth L i).target.piecewise
      (fun z => W.fn ((complexFibreLineFrameChart C σ hSmooth L i).symm z)) (fun _ => 0) := by
    funext z
    simp [ComplexFibreSmoothWeight.chart, Set.piecewise]
  rw [h]
  exact hc.measurable_piecewise continuous_const.continuousOn
    (complexFibreLineFrameChart C σ hSmooth L i).open_target.measurableSet

/-- Multiplication of an actual smooth section by the weight. -/
def ComplexFibreSmoothWeight.sectionMul (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ →ₗ[ℂ]
      complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ where
  toFun f := ⟨fun i z => (W.fn ((complexFibreOpenLineFrameChart C σ hSmooth L ⊤ i).symm z.val) : ℂ) *
      f.val i z, by
    refine ⟨fun i => ?_, fun i j z hz => ?_⟩
    · obtain ⟨F,hF,hFf⟩ := f.property.1 i
      have hW : ContDiffOn ℝ ∞
          (fun z => (W.fn ((complexFibreOpenLineFrameChart C σ hSmooth L ⊤ i).symm z) : ℂ))
          (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ i).target :=
        Complex.ofRealCLM.contDiff.comp_contDiffOn ((W.smooth i).mono fun z hz => hz.1)
      refine ⟨fun z => (W.fn ((complexFibreOpenLineFrameChart C σ hSmooth L ⊤ i).symm z) : ℂ) * F z,
        hW.mul hF, fun z => ?_⟩
      simp only [hFf z]
    · have hinv : (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ j).symm
          (((complexFibreOpenLineFrameChart C σ hSmooth L ⊤ i).symm.trans
            (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ j)) z) =
          (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ i).symm z := by
        rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
        exact (complexFibreOpenLineFrameChart C σ hSmooth L ⊤ j).left_inv hz.2
      change (W.fn _ : ℂ) * f.val i ⟨z, hz.1⟩ = _ * ((W.fn _ : ℂ) * f.val j _)
      rw [f.property.2 i j z hz, hinv]
      ring⟩
  map_add' f g := by
    apply Subtype.ext
    funext i z
    change (W.fn _ : ℂ) * (f.val i z + g.val i z) = (W.fn _ : ℂ) * f.val i z + (W.fn _ : ℂ) * g.val i z
    ring
  map_smul' a f := by
    apply Subtype.ext
    funext i z
    change (W.fn _ : ℂ) * (a * f.val i z) = a * ((W.fn _ : ℂ) * f.val i z)
    ring

theorem ComplexFibreSmoothWeight.sectionMul_coefficient (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤)
    (i : ComplexFibreLineFrameChartIndex C σ L) (z : ℂ) :
    complexFibreOriginalLineCoefficient C σ hSmooth L (W.sectionMul f) i z =
      (W.chart i z : ℂ) * complexFibreOriginalLineCoefficient C σ hSmooth L f i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target
  · rw [complexFibreOriginalLineCoefficient, complexFibreOriginalLineCoefficient, dif_pos hz,
      dif_pos hz, W.chart_of_mem i hz]
    rfl
  · rw [complexFibreOriginalLineCoefficient, complexFibreOriginalLineCoefficient, dif_neg hz,
      dif_neg hz, mul_zero]

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

theorem ComplexFibreSmoothWeight.sectionMul_energyDensity (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) (z : ℂ) :
    complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H (W.sectionMul f) i z =
      W.chart i.val z ^ 2 * complexFibreSupportedScalarEnergyDensity C σ hSmooth L P A H f i z := by
  simp only [complexFibreSupportedScalarEnergyDensity, complexFibreLineScalarEnergyDensity,
    W.sectionMul_coefficient, Complex.normSq_mul, Complex.normSq_ofReal]
  ring

theorem ComplexFibreSmoothWeight.sectionMul_energy_le (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedScalarEnergy C σ hSmooth L P A H (W.sectionMul f) ≤
      W.bound ^ 2 * complexFibreIntegratedScalarEnergy C σ hSmooth L P A H f := by
  unfold complexFibreIntegratedScalarEnergy
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← integral_const_mul]
  refine integral_mono (complexFibreSupportedScalarEnergyDensity_integrable C σ hSmooth L P A H _ i)
    ((complexFibreSupportedScalarEnergyDensity_integrable C σ hSmooth L P A H f i).const_mul _)
    fun z => ?_
  rw [W.sectionMul_energyDensity]
  have hsq : W.chart i.val z ^ 2 ≤ W.bound ^ 2 := by
    have := W.abs_chart_le i.val z
    nlinarith [abs_nonneg (W.chart i.val z), sq_abs (W.chart i.val z)]
  exact mul_le_mul_of_nonneg_right hsq
    (complexFibreSupportedScalarEnergyDensity_nonneg C σ hSmooth L P A H f i z)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "emb" => complexFibreLineL2Embedding C σ hSmooth L P A H
local notation "eqv" => complexFibreLineEnergySectionEquiv C σ hSmooth L P A H

/-- The weight multiplication on smooth sections, as a map into the Hilbert completion. -/
def ComplexFibreSmoothWeight.sectionMulL2 (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    ComplexFibreLineEnergySection C σ hSmooth L P A H →ₗ[ℂ] E :=
  (emb).toLinearMap ∘ₗ ((eqv).symm.toLinearMap ∘ₗ (W.sectionMul ∘ₗ (eqv).toLinearMap))

theorem ComplexFibreSmoothWeight.sectionMulL2_norm_le (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    ‖W.sectionMulL2 P A H f‖ ≤ W.bound * ‖emb f‖ := by
  have h1 := complexFibreLineL2Embedding_norm_sq C σ hSmooth L P A H
    ((eqv).symm (W.sectionMul (eqv f)))
  have h2 := complexFibreLineL2Embedding_norm_sq C σ hSmooth L P A H f
  simp only [LinearEquiv.apply_symm_apply] at h1
  have hle := W.sectionMul_energy_le P A H (eqv f)
  have hsq : ‖W.sectionMulL2 P A H f‖ ^ 2 ≤ (W.bound * ‖emb f‖) ^ 2 := by
    change ‖emb ((eqv).symm (W.sectionMul (eqv f)))‖ ^ 2 ≤ _
    rw [h1, mul_pow, h2]
    exact hle
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg W.bound_nonneg (norm_nonneg _))).mp hsq

/-- The multiplication operator `M_φ` on the actual Hilbert completion. -/
def ComplexFibreSmoothWeight.l2Mul (W : ComplexFibreSmoothWeight C σ hSmooth L) : E →L[ℂ] E :=
  (W.sectionMulL2 P A H).extendOfNorm (emb).toLinearMap

theorem ComplexFibreSmoothWeight.l2Mul_coe (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    W.l2Mul P A H (emb f) = emb ((eqv).symm (W.sectionMul (eqv f))) :=
  LinearMap.extendOfNorm_eq (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H)
    ⟨W.bound, W.sectionMulL2_norm_le P A H⟩ f

theorem ComplexFibreSmoothWeight.l2Mul_norm_le (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    ‖W.l2Mul P A H‖ ≤ W.bound :=
  LinearMap.opNorm_extendOfNorm_le (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H)
    W.bound_nonneg (W.sectionMulL2_norm_le P A H)

/-! ### The weight on the counted chart planes -/

local instance weightedSpectralIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μc" => finiteChartPlaneMeasure P.frames
local notation "F" => Lp ℂ 2 μc
local notation "Left" =>
  ContinuousLinearMap.comp (complexFibreFiniteChartSynthesis C σ hSmooth L P A H)
    (finiteChartPlaneL2ToArray P.frames)
local notation "Right" =>
  ContinuousLinearMap.comp (finiteChartPlaneL2FromArray P.frames)
    (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H)

/-- The weight on the disjoint union of chart planes: `φ̃(i,z) = Φ(chart_i⁻¹ z)`. -/
def ComplexFibreSmoothWeight.plane (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (x : P.frames × ℂ) : ℝ :=
  W.chart x.1.val x.2

theorem ComplexFibreSmoothWeight.plane_measurable (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    Measurable (W.plane P) :=
  measurable_from_prod_countable_right fun i => W.chart_measurable i.val

theorem ComplexFibreSmoothWeight.norm_plane_le (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (x : P.frames × ℂ) : ‖((W.plane P x : ℝ) : ℂ)‖ ≤ W.bound := by
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact W.abs_chart_le _ _

theorem ComplexFibreSmoothWeight.plane_memLp_top (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    MemLp (fun x => ((W.plane P x : ℝ) : ℂ)) ⊤ μc :=
  memLp_top_of_bound
    (Complex.measurable_ofReal.comp (W.plane_measurable P)).aestronglyMeasurable
    W.bound (ae_of_all _ (W.norm_plane_le P))

/-- Multiplication by the plane weight on the counted L² space. -/
def ComplexFibreSmoothWeight.planeMul (W : ComplexFibreSmoothWeight C σ hSmooth L) : F →L[ℂ] F :=
  (ContinuousLinearMap.mul ℂ ℂ).holderL μc ⊤ 2 2 ((W.plane_memLp_top P).toLp _)

theorem ComplexFibreSmoothWeight.planeMul_ae (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : F) :
    (W.planeMul P u : P.frames × ℂ → ℂ) =ᵐ[μc] fun x => ((W.plane P x : ℝ) : ℂ) * u x := by
  have h := (ContinuousLinearMap.mul ℂ ℂ).coeFn_holder (r := 2) ((W.plane_memLp_top P).toLp _) u
  filter_upwards [h, (W.plane_memLp_top P).coeFn_toLp] with x hx hφ
  change (ContinuousLinearMap.mul ℂ ℂ).holder 2 _ u x = _
  rw [hx]
  simp [hφ]

theorem ComplexFibreSmoothWeight.coefficientTest_sectionMul
    (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (j : P.frames) (z : ℂ) :
    complexFibrePartitionCoefficientTest C σ hSmooth L P j (W.sectionMul f) z =
      (W.chart j.val z : ℂ) * complexFibrePartitionCoefficientTest C σ hSmooth L P j f z := by
  classical
  change (complexFibrePartitionChartWeight C σ hSmooth L P j z) •
      complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ (W.sectionMul f) j.val z =
    (W.chart j.val z : ℂ) * ((complexFibrePartitionChartWeight C σ hSmooth L P j z) •
      complexFibreOpenLineZeroRepresentative C σ hSmooth L ⊤ f j.val z)
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L j.val).target
  · rw [← complexFibreOriginalLineCoefficient_eq_representative C σ hSmooth L _ _ hz,
      ← complexFibreOriginalLineCoefficient_eq_representative C σ hSmooth L _ _ hz,
      W.sectionMul_coefficient, Complex.real_smul, Complex.real_smul]
    ring
  · simp [complexFibrePartitionChartWeight, hz]

theorem ComplexFibreSmoothWeight.right_coe_ae
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    ((Right) (emb f) : P.frames × ℂ → ℂ) =ᵐ[μc] fun x =>
      complexFibrePartitionCoefficientTest C σ hSmooth L P x.1 (eqv f) x.2 := by
  have hc : complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H (emb f) =
      fun j => chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P j (eqv f)) :=
    complexFibreLineL2FiniteCoordinates_coe C σ hSmooth L P A H f
  change (finiteChartPlaneL2Assemble P.frames
    (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H (emb f)) : P.frames × ℂ → ℂ) =ᵐ[μc] _
  rw [hc]
  have hall : ∀ᵐ z : ℂ ∂volume, ∀ j : P.frames,
      chartTestL2 (complexFibrePartitionCoefficientTest C σ hSmooth L P j (eqv f)) z =
        complexFibrePartitionCoefficientTest C σ hSmooth L P j (eqv f) z :=
    ae_all_iff.2 fun j => coeFn_chartTestL2 _
  have hp := (Measure.quasiMeasurePreserving_snd
    (μ := (Measure.count : Measure P.frames)) (ν := (volume : Measure ℂ))).ae hall
  filter_upwards [finiteChartPlaneL2Assemble_ae P.frames _, hp] with x hx h
  exact hx.trans (h x.1)

/-- The coordinate map intertwines the surface multiplication and the plane multiplication. -/
theorem ComplexFibreSmoothWeight.right_l2Mul (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    (Right).comp (W.l2Mul P A H) = (W.planeMul P).comp (Right) := by
  apply ContinuousLinearMap.ext
  intro f
  apply (complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H).induction_on
    (p := fun f => (Right) (W.l2Mul P A H f) = W.planeMul P ((Right) f)) f
  · exact isClosed_eq ((Right).continuous.comp (W.l2Mul P A H).continuous)
      ((W.planeMul P).continuous.comp (Right).continuous)
  · intro s
    rw [W.l2Mul_coe]
    apply Lp.ext
    have h1 := ComplexFibreSmoothWeight.right_coe_ae P A H ((eqv).symm (W.sectionMul (eqv s)))
    have h2 := ComplexFibreSmoothWeight.right_coe_ae P A H s
    filter_upwards [h1, h2, W.planeMul_ae P ((Right) (emb s))] with x hx1 hx2 hx3
    rw [hx1, hx3, hx2, LinearEquiv.apply_symm_apply, W.coefficientTest_sectionMul]
    rfl

/-! ### The weighted spectral trace -/

local notation "S" => complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H
local notation "Op" => complexFibreFrozenCorrectedOperator C σ hSmooth L P A H
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "Bs" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "Heat" => complexFibreIntegratedHeatReal C σ hSmooth L P A H

/-- The weighted counted kernel `φ̃(x) Hcorr(t,x,y)` as a Schur operator. -/
def ComplexFibreSmoothWeight.weightedSchur (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) : L2SchurKernel μc μc :=
  (S t ht htτ).leftMul (fun x => ((W.plane P x : ℝ) : ℂ))
    (Complex.measurable_ofReal.comp (W.plane_measurable P)) W.bound W.bound_nonneg
    (W.norm_plane_le P)

theorem complexFibreFrozenCorrected_range (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    ((Right).comp Left).comp (S t ht htτ).operator = (S t ht htτ).operator := by
  rw [← complexFibreFrozenCountedProjection_eq_analysis_synthesis C σ hSmooth L P A H]
  exact complexFibreFrozenCountedProjection_corrected C σ hSmooth L P A H t ht htτ

theorem ComplexFibreSmoothWeight.weightedSchur_operator
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    ((Right).comp (W.l2Mul P A H)).comp ((Left).comp (S t ht htτ).operator) =
      (W.weightedSchur P A H t ht htτ).operator := by
  apply ContinuousLinearMap.ext
  intro u
  have h1 : (Right) (W.l2Mul P A H ((Left) ((S t ht htτ).operator u))) =
      W.planeMul P ((S t ht htτ).operator u) := by
    have h := congrArg (fun T : E →L[ℂ] F => T ((Left) ((S t ht htτ).operator u)))
      (W.right_l2Mul P A H)
    have hr := congrArg (fun T : F →L[ℂ] F => T u) (complexFibreFrozenCorrected_range P A H t ht htτ)
    simp only [ContinuousLinearMap.comp_apply] at h hr
    rw [hr] at h
    exact h
  change (Right) (W.l2Mul P A H ((Left) ((S t ht htτ).operator u))) = _
  rw [h1]
  apply Lp.ext
  filter_upwards [W.planeMul_ae P ((S t ht htτ).operator u),
    (S t ht htτ).leftMul_operator_ae _ (Complex.measurable_ofReal.comp (W.plane_measurable P))
      W.bound W.bound_nonneg (W.norm_plane_le P) u] with x h1 h2
  rw [h1]
  exact h2.symm

theorem ComplexFibreSmoothWeight.weightedSchur_kernel_memLp
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    MemLp (Function.uncurry (W.weightedSchur P A H t ht htτ).kernel) 2 ((μc).prod μc) := by
  apply L2SchurKernel.leftMul_memLp
  rw [complexFibreFrozenCorrectedCountedSchur_kernel]
  exact (complexFibreFrozenCorrectedCountedKernel_memLp_two_and_square_bound
    C σ hSmooth L P A H t ht htτ).1

theorem complexFibreIntegratedHeatReal_basis (r : ℝ) (hr : 0 ≤ r) (i : I) :
    Heat r (Bs i) = (Real.exp (-r * eigenvalue i) : ℂ) • Bs i := by
  classical
  apply (Bs).repr.injective
  ext j
  rw [complexFibreIntegratedHeatReal_repr C σ hSmooth L P A H hr, map_smul, lp.coeFn_smul,
    Pi.smul_apply, smul_eq_mul, HilbertBasis.repr_self]
  by_cases hij : j = i
  · subst hij; rfl
  · simp [lp.single_apply, hij]

theorem inner_complexFibreIntegratedHeatReal_basis (r : ℝ) (hr : 0 ≤ r) (i : I) (v : E) :
    ⟪Bs i, Heat r v⟫_ℂ = (Real.exp (-r * eigenvalue i) : ℂ) * ⟪Bs i, v⟫_ℂ := by
  rw [← HilbertBasis.repr_apply_apply, complexFibreIntegratedHeatReal_repr C σ hSmooth L P A H hr,
    HilbertBasis.repr_apply_apply]

/-- **The weighted spectral heat trace.** For a smooth bounded weight `Φ` on `X_σ`, with
multiplication operator `M_Φ` on the actual Hilbert completion and chart-plane pullback `φ̃`,
`∑_i e^{-tλ_i} ⟨e_i, M_Φ e_i⟩ = ∫ φ̃(x) K_t(x,x) dµ₀(x)`, absolutely convergent. -/
theorem ComplexFibreSmoothWeight.spectral_sum_diagonal
    (W : ComplexFibreSmoothWeight C σ hSmooth L) {T : ℝ} (hT : 0 < T) (hTτ : T ≤ τ) :
    Summable (fun i : I => ‖(Real.exp (-T * eigenvalue i) : ℂ) * ⟪Bs i, W.l2Mul P A H (Bs i)⟫_ℂ‖) ∧
      HasSum (fun i : I => (Real.exp (-T * eigenvalue i) : ℂ) * ⟪Bs i, W.l2Mul P A H (Bs i)⟫_ℂ)
        (∫ x, ((W.plane P x : ℝ) : ℂ) * Hcorr T x x ∂μc) := by
  classical
  set t := T / 2 with ht_def
  have ht : 0 < t := half_pos hT
  have htτ : t ≤ τ := by linarith
  obtain ⟨idx,hidx,⟨b⟩⟩ := exists_finiteChartPlane_countable_hilbertBasis P.frames
  letI : Countable idx := hidx
  let Sφ := W.weightedSchur P A H t ht htτ
  let St := S t ht htτ
  have hSφ := W.weightedSchur_kernel_memLp P A H t ht htτ
  have hSt : MemLp (Function.uncurry St.kernel) 2 ((μc).prod μc) := by
    change MemLp (Function.uncurry (S t ht htτ).kernel) 2 _
    rw [complexFibreFrozenCorrectedCountedSchur_kernel]
    exact (complexFibreFrozenCorrectedCountedKernel_memLp_two_and_square_bound
      C σ hSmooth L P A H t ht htτ).1
  -- the two Hilbert–Schmidt factors
  let Amap : E →L[ℂ] F := Sφ.operator.comp (Right)
  let Bmap : F →L[ℂ] E := (Left).comp St.operator
  have hSφsq := (Sφ.hasSum_operator_norm_sq b hSφ).summable
  have hStsq := (St.hasSum_operator_norm_sq b hSt).summable
  have hA : Summable (fun i => ‖Amap (Bs i)‖^2) :=
    (complexHilbertBasis_comp_right_square_sum Bs b b Sφ.operator (Right) hSφsq).1
  have hB : Summable (fun j => ‖Bmap (b j)‖^2) :=
    (summable_norm_sq_continuousLinearMap_apply (Left) (fun j => St.operator (b j)) hStsq).1
  have hcyc := complexHilbertBasis_cyclic_product_diagonal Bs b Amap Bmap hA hB
  -- E side: B ∘ A = Op t ∘ M ∘ Op t
  have hBA (i : I) : ⟪Bs i, (Bmap.comp Amap) (Bs i)⟫_ℂ =
      (Real.exp (-T * eigenvalue i) : ℂ) * ⟪Bs i, W.l2Mul P A H (Bs i)⟫_ℂ := by
    have hop := W.weightedSchur_operator P A H t ht htτ
    have hv : (Bmap.comp Amap) (Bs i) = Op t (W.l2Mul P A H (Op t (Bs i))) := by
      rw [complexFibreFrozenCorrectedOperator_eq_counted_comp C σ hSmooth L P A H t ht htτ]
      change (Left) (St.operator (Sφ.operator ((Right) (Bs i)))) = _
      rw [← hop]
      rfl
    rw [hv, complexFibreFrozenCorrectedOperator_eq_integratedHeat C σ hSmooth L P A H ht htτ,
      complexFibreFrozenCorrectedOperator_eq_integratedHeat C σ hSmooth L P A H ht htτ,
      inner_complexFibreIntegratedHeatReal_basis P A H t ht.le,
      complexFibreIntegratedHeatReal_basis P A H t ht.le, map_smul, inner_smul_right, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    rw [ht_def]
    ring
  -- F side: A ∘ B = Sφ ∘ St
  have hAB : Amap.comp Bmap = Sφ.operator.comp St.operator := by
    have hr := complexFibreFrozenCorrected_range P A H t ht htτ
    apply ContinuousLinearMap.ext
    intro u
    have hu := congrArg (fun T : F →L[ℂ] F => T u) hr
    simp only [ContinuousLinearMap.comp_apply] at hu ⊢
    exact congrArg Sφ.operator hu
  have hF := Sφ.product_diagonal_spatial_integral St b hSφ hSt
  have hdiag : (fun x => Sφ.spatialProductKernel St x x) =
      fun x => ((W.plane P x : ℝ) : ℂ) * Hcorr T x x := by
    funext x
    have hhalf := complexFibreFrozenCorrectedCountedKernel_diagonal_half_time
      C σ hSmooth L P A H hT hTτ x
    rw [hhalf, ← integral_const_mul]
    unfold L2SchurKernel.spatialProductKernel
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    change (((W.plane P x : ℝ) : ℂ) * (S t ht htτ).kernel x y) * (S t ht htτ).kernel y x = _
    rw [complexFibreFrozenCorrectedCountedSchur_kernel, ht_def, mul_assoc]
  rw [hdiag, ← hAB] at hF
  have hsumE : Summable (fun i : I =>
      (Real.exp (-T * eigenvalue i) : ℂ) * ⟪Bs i, W.l2Mul P A H (Bs i)⟫_ℂ) := by
    have h := hcyc.1.of_norm
    simpa only [hBA] using h
  refine ⟨by simpa only [hBA] using hcyc.1, ?_⟩
  have htsum := hcyc.2.2
  simp only [hBA] at htsum
  rw [hF.2.2.tsum_eq] at htsum
  rw [← htsum]
  exact hsumE.hasSum

/-- The chart family of the weight, as used by the Seeley expansion. -/
def ComplexFibreSmoothWeight.charts (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    P.frames → ℂ → ℝ :=
  fun i z => W.chart i.val z

theorem ComplexFibreSmoothWeight.charts_contDiffOn (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (i : P.frames) :
    ContDiffOn ℝ ∞ (W.charts P i) (complexFibreLineFrameTarget C σ hSmooth L i.val) :=
  W.chart_contDiffOn i.val

/-- **Weighted spectral Seeley expansion.** For a smooth weight `Φ` on `X_σ`,
`∑_i e^{-tλ_i} ⟨e_i, M_Φ e_i⟩ = (∫Φ dµ)/(π t) + (1/12π) ∫ Φ K dµ - W_logH(Φ)/(8π) + O(√t)`. -/
theorem ComplexFibreSmoothWeight.exists_spectral_seeley
    (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    ∃ τ' > 0, τ' ≤ τ ∧ ∃ B ≥ 0, ∀ t > 0, t ≤ τ' →
      Summable (fun i : I => ‖(Real.exp (-t * eigenvalue i) : ℂ) * ⟪Bs i, W.l2Mul P A H (Bs i)⟫_ℂ‖) ∧
      ‖(∑' i : I, (Real.exp (-t * eigenvalue i) : ℂ) * ⟪Bs i, W.l2Mul P A H (Bs i)⟫_ℂ) -
        (complexFibreWeightedHeatAreaIntegral C σ hSmooth L P A (W.charts P) / ((Real.pi*t : ℝ) : ℂ) +
          complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P) /
            ((12*Real.pi : ℝ) : ℂ) -
          complexFibreWeightedHeatLineLogIntegral C σ hSmooth L P H (W.charts P) /
            ((8*Real.pi : ℝ) : ℂ))‖ ≤ B * Real.sqrt t := by
  obtain ⟨τ',hτ',hτ'g,B,hB,h⟩ := exists_complexFibreSeeleyWeightedHeatTraceAsymptotic
    C σ hSmooth L P A H (W.charts P) (W.charts_contDiffOn P)
  refine ⟨τ',hτ',hτ'g,B,hB,fun t ht htτ' => ?_⟩
  obtain ⟨hsum,hhas⟩ := W.spectral_sum_diagonal P A H ht (htτ'.trans hτ'g)
  refine ⟨hsum,?_⟩
  rw [hhas.tsum_eq]
  exact h t ht htτ'

/-- The same with a flat line metric (`Δ log H_i = 0`, e.g. the scalar case `L = O`):
`∑_i e^{-tλ_i} ⟨e_i, M_Φ e_i⟩ = (∫Φ dµ)/(π t) + (1/12π) ∫ Φ K dµ + O(√t)`. -/
theorem ComplexFibreSmoothWeight.exists_spectral_seeley_of_flat_line
    (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (hflat : ∀ i : P.frames, ∀ z ∈ (complexFibreLineFrameTarget C σ hSmooth L i.val : Set ℂ),
      chartHeatMetricJetLaplacian (fun w => Real.log (H.weight i.val w)) z = 0) :
    ∃ τ' > 0, τ' ≤ τ ∧ ∃ B ≥ 0, ∀ t > 0, t ≤ τ' →
      Summable (fun i : I => ‖(Real.exp (-t * eigenvalue i) : ℂ) * ⟪Bs i, W.l2Mul P A H (Bs i)⟫_ℂ‖) ∧
      ‖(∑' i : I, (Real.exp (-t * eigenvalue i) : ℂ) * ⟪Bs i, W.l2Mul P A H (Bs i)⟫_ℂ) -
        (complexFibreWeightedHeatAreaIntegral C σ hSmooth L P A (W.charts P) / ((Real.pi*t : ℝ) : ℂ) +
          complexFibreWeightedCurvatureIntegral C σ hSmooth L P A (W.charts P) /
            ((12*Real.pi : ℝ) : ℂ))‖ ≤ B * Real.sqrt t := by
  obtain ⟨τ',hτ',hτ'g,B,hB,h⟩ := W.exists_spectral_seeley P A H
  refine ⟨τ',hτ',hτ'g,B,hB,fun t ht htτ' => ?_⟩
  obtain ⟨hs,he⟩ := h t ht htτ'
  refine ⟨hs,?_⟩
  rwa [complexFibreWeightedHeatLineLogIntegral_eq_zero_of_flat C σ hSmooth L P H _ hflat,
    zero_div, sub_zero] at he

/-! ### `M_Φ` is the symmetric multiplication operator -/

theorem ComplexFibreSmoothWeight.pairingDensity_sectionMul_left
    (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) (z : ℂ) :
    complexFibreSupportedLinePairingDensity C σ hSmooth L P A H (W.sectionMul f) g i z =
      (W.chart i.val z : ℂ) * complexFibreSupportedLinePairingDensity C σ hSmooth L P A H f g i z := by
  simp only [complexFibreSupportedLinePairingDensity, W.sectionMul_coefficient, star_mul',
    Complex.star_def, Complex.conj_ofReal, Complex.real_smul]
  ring

theorem ComplexFibreSmoothWeight.pairingDensity_sectionMul_right
    (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) (z : ℂ) :
    complexFibreSupportedLinePairingDensity C σ hSmooth L P A H f (W.sectionMul g) i z =
      (W.chart i.val z : ℂ) * complexFibreSupportedLinePairingDensity C σ hSmooth L P A H f g i z := by
  simp only [complexFibreSupportedLinePairingDensity, W.sectionMul_coefficient, Complex.real_smul]
  ring

/-- On smooth sections, `⟨f, M_Φ g⟩ = ∑_i ∫ ρ_i Φ_i A_i H_i \bar f_i g_i`, i.e. `∫ Φ ⟨f,g⟩_H dµ`. -/
theorem ComplexFibreSmoothWeight.inner_l2Mul_coe (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (f g : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    ⟪emb f, W.l2Mul P A H (emb g)⟫_ℂ =
      ∑ i : P.frames, ∫ z, (W.chart i.val z : ℂ) *
        complexFibreSupportedLinePairingDensity C σ hSmooth L P A H (eqv f) (eqv g) i z := by
  rw [W.l2Mul_coe, complexFibreLineL2Embedding_inner, LinearEquiv.apply_symm_apply]
  unfold complexFibreIntegratedLinePairing
  simp only [W.pairingDensity_sectionMul_right]

theorem ComplexFibreSmoothWeight.inner_l2Mul_symm (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (f g : E) : ⟪W.l2Mul P A H f, g⟫_ℂ = ⟪f, W.l2Mul P A H g⟫_ℂ := by
  have hd := complexFibreLineL2Embedding_denseRange C σ hSmooth L P A H
  have hM := (W.l2Mul P A H).continuous
  refine hd.induction_on (p := fun f => ∀ g, ⟪W.l2Mul P A H f, g⟫_ℂ = ⟪f, W.l2Mul P A H g⟫_ℂ)
    f ?_ ?_ g
  · simp only [Set.setOf_forall]
    exact isClosed_iInter fun g => isClosed_eq ((hM.inner continuous_const))
      (continuous_id.inner continuous_const)
  · intro s g
    refine hd.induction_on (p := fun g => ⟪W.l2Mul P A H (emb s), g⟫_ℂ =
      ⟪emb s, W.l2Mul P A H g⟫_ℂ) g ?_ ?_
    · exact isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner hM)
    · intro s'
      rw [W.l2Mul_coe, W.l2Mul_coe, complexFibreLineL2Embedding_inner,
        complexFibreLineL2Embedding_inner, LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
      unfold complexFibreIntegratedLinePairing
      simp only [W.pairingDensity_sectionMul_left, W.pairingDensity_sectionMul_right]

theorem ComplexFibreSmoothWeight.inner_l2Mul_self_im (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (f : E) : (⟪f, W.l2Mul P A H f⟫_ℂ).im = 0 := by
  have h := W.inner_l2Mul_symm P A H f f
  rw [← inner_conj_symm] at h
  have := congrArg Complex.im h
  simp only [Complex.conj_im] at this
  linarith

/-! ### The conformal family `A_u = e^{uΦ} A`: quadratic-form comparison -/

/-- The weight `e^{uΦ}`. -/
def ComplexFibreSmoothWeight.expWeight (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) :
    ComplexFibreSmoothWeight C σ hSmooth L where
  fn p := Real.exp (u * W.fn p)
  smooth i := Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul (W.smooth i))
  bound := Real.exp (|u| * W.bound)
  bound_nonneg := (Real.exp_pos _).le
  abs_le p := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    calc u * W.fn p ≤ |u * W.fn p| := le_abs_self _
      _ = |u| * |W.fn p| := abs_mul _ _
      _ ≤ |u| * W.bound := mul_le_mul_of_nonneg_left (W.abs_le p) (abs_nonneg _)

/-- The conformally rescaled area density `e^{uΦ} A` (a genuine area density: the
transition law holds because `Φ` is a function on the surface). -/
def ComplexFibreSmoothWeight.conformalArea (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ) :
    ComplexFibreSmoothAreaDensity C σ hSmooth L where
  weight i z := Real.exp (u * W.chart i z) * A.weight i z
  smooth i := (Real.contDiff_exp.comp_contDiffOn
    (contDiffOn_const.mul (W.chart_contDiffOn i))).mul (A.smooth i)
  positive i z hz := mul_pos (Real.exp_pos _) (A.positive i z hz)
  transition i j z hz := by
    have hzi : z ∈ (complexFibreLineFrameChart C σ hSmooth L i).target := hz.1
    have hzj : ((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
        (complexFibreLineFrameChart C σ hSmooth L j)) z ∈
        (complexFibreLineFrameChart C σ hSmooth L j).target := by
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      exact (complexFibreLineFrameChart C σ hSmooth L j).map_source hz.2
    have hinv : (complexFibreLineFrameChart C σ hSmooth L j).symm
        (((complexFibreLineFrameChart C σ hSmooth L i).symm.trans
          (complexFibreLineFrameChart C σ hSmooth L j)) z) =
        (complexFibreLineFrameChart C σ hSmooth L i).symm z := by
      rw [OpenPartialHomeomorph.coe_trans, Function.comp_apply]
      exact (complexFibreLineFrameChart C σ hSmooth L j).left_inv hz.2
    rw [W.chart_of_mem i hzi, W.chart_of_mem j hzj, hinv, A.transition i j z hz]
    ring

theorem ComplexFibreSmoothWeight.conformalArea_zero (W : ComplexFibreSmoothWeight C σ hSmooth L) :
    (W.conformalArea A 0).weight = A.weight := by
  funext i z
  simp [ComplexFibreSmoothWeight.conformalArea]

/-- The Dirichlet (∂̄-energy) form does not involve the area density, so it is the same
for every member of the conformal family. -/
theorem complexFibreIntegratedDbarEnergy_area_independent
    (f : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) :
    complexFibreIntegratedDbarEnergy C σ hSmooth L P H f =
      complexFibreIntegratedDbarEnergy C σ hSmooth L P H f := rfl

/-- **Mass-form comparison.** The L² pairing of the conformal metric `e^{uΦ}A` is the
pairing of `A` against the multiplication operator `M_{e^{uΦ}}` on the `A`-completion. -/
theorem ComplexFibreSmoothWeight.conformal_pairing_eq_inner_l2Mul
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (u : ℝ)
    (f g : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    complexFibreIntegratedLinePairing C σ hSmooth L P (W.conformalArea A u) H (eqv f) (eqv g) =
      ⟪emb f, (W.expWeight u).l2Mul P A H (emb g)⟫_ℂ := by
  classical
  rw [(W.expWeight u).inner_l2Mul_coe P A H]
  unfold complexFibreIntegratedLinePairing
  refine Finset.sum_congr rfl fun i _ => integral_congr_ae (ae_of_all _ fun z => ?_)
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth L i.val).target
  · beta_reduce
    rw [(W.expWeight u).chart_of_mem i.val hz]
    simp only [complexFibreSupportedLinePairingDensity, ComplexFibreSmoothWeight.conformalArea,
      ComplexFibreSmoothWeight.expWeight, W.chart_of_mem i.val hz, Complex.real_smul]
    push_cast
    ring
  · simp [complexFibreSupportedLinePairingDensity, complexFibrePartitionChartWeight, hz]

theorem ComplexFibreSmoothWeight.conformal_pairingDensity (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (u : ℝ) (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (i : P.frames) (z : ℂ) :
    complexFibreSupportedLinePairingDensity C σ hSmooth L P (W.conformalArea A u) H f g i z =
      (Real.exp (u * W.chart i.val z) : ℂ) *
        complexFibreSupportedLinePairingDensity C σ hSmooth L P A H f g i z := by
  simp only [complexFibreSupportedLinePairingDensity, ComplexFibreSmoothWeight.conformalArea,
    Complex.real_smul]
  push_cast
  ring

/-- **First variation of the mass form.** Along the conformal family, for smooth sections,
`d/du ⟨f,g⟩_{A_u} = ∑_i ∫ Φ_i · (pairing density of A_u)`, i.e. `⟨f, M_Φ g⟩_{A_u}`. -/
theorem ComplexFibreSmoothWeight.conformal_pairing_hasDerivAt
    (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (u₀ : ℝ) :
    HasDerivAt (fun u => complexFibreIntegratedLinePairing C σ hSmooth L P (W.conformalArea A u) H f g)
      (∑ i : P.frames, ∫ z, (W.chart i.val z : ℂ) *
        complexFibreSupportedLinePairingDensity C σ hSmooth L P (W.conformalArea A u₀) H f g i z) u₀ := by
  unfold complexFibreIntegratedLinePairing
  apply HasDerivAt.fun_sum
  intro i _
  set D := complexFibreSupportedLinePairingDensity C σ hSmooth L P A H f g i with hD
  set c := W.chart i.val with hc
  have hDint : Integrable D := complexFibreSupportedLinePairingDensity_integrable C σ hSmooth L P A H f g i
  have hcm : Measurable c := W.chart_measurable i.val
  have hcb : ∀ z, |c z| ≤ W.bound := W.abs_chart_le i.val
  simp only [W.conformal_pairingDensity P A H]
  let Fu : ℝ → ℂ → ℂ := fun u z => (Real.exp (u * c z) : ℂ) * D z
  let Fd : ℝ → ℂ → ℂ := fun u z => ((c z * Real.exp (u * c z) : ℝ) : ℂ) * D z
  have hFm (u : ℝ) : AEStronglyMeasurable (Fu u) volume :=
    ((Complex.measurable_ofReal.comp (Real.measurable_exp.comp
      (measurable_const.mul hcm))).aestronglyMeasurable).mul hDint.aestronglyMeasurable
  have hFdm (u : ℝ) : AEStronglyMeasurable (Fd u) volume :=
    ((Complex.measurable_ofReal.comp (hcm.mul (Real.measurable_exp.comp
      (measurable_const.mul hcm)))).aestronglyMeasurable).mul hDint.aestronglyMeasurable
  set Kb := W.bound * Real.exp ((|u₀| + 1) * W.bound) with hKb
  have hbound : ∀ z, ∀ u ∈ ball u₀ 1, ‖Fd u z‖ ≤ Kb * ‖D z‖ := by
    intro z u hu
    have hu' : |u| ≤ |u₀| + 1 := by
      have := mem_ball_iff_norm.mp hu
      rw [Real.norm_eq_abs] at this
      calc |u| = |(u - u₀) + u₀| := by ring_nf
        _ ≤ |u - u₀| + |u₀| := abs_add_le _ _
        _ ≤ _ := by linarith
    have hexp : Real.exp (u * c z) ≤ Real.exp ((|u₀| + 1) * W.bound) := by
      rw [Real.exp_le_exp]
      calc u * c z ≤ |u * c z| := le_abs_self _
        _ = |u| * |c z| := abs_mul _ _
        _ ≤ (|u₀| + 1) * W.bound :=
          mul_le_mul hu' (hcb z) (abs_nonneg _) (by positivity)
    simp only [Fd, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hcb z) hexp (Real.exp_pos _).le W.bound_nonneg)
      (norm_nonneg _)
  have hderiv : ∀ z, ∀ u ∈ ball u₀ 1, HasDerivAt (fun u => Fu u z) (Fd u z) u := by
    intro z u _
    have h := (((hasDerivAt_id u).mul_const (c z)).exp).ofReal_comp.mul_const (D z)
    convert h using 1
    simp only [Fd, id, one_mul]
    push_cast
    ring
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (x₀ := u₀) (bound := fun z => Kb * ‖D z‖) (Metric.ball_mem_nhds u₀ one_pos)
    (Filter.Eventually.of_forall hFm)
    (((hDint.norm.const_mul (Real.exp ((|u₀|+1) * W.bound))).mono'
      (hFm u₀) (ae_of_all _ fun z => by
        simp only [Fu, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        rw [Real.exp_le_exp]
        calc u₀ * c z ≤ |u₀ * c z| := le_abs_self _
          _ = |u₀| * |c z| := abs_mul _ _
          _ ≤ (|u₀| + 1) * W.bound :=
            mul_le_mul (by linarith) (hcb z) (abs_nonneg _) (by positivity))))
    (hFdm u₀) (ae_of_all _ (hbound)) (hDint.norm.const_mul Kb) (ae_of_all _ hderiv)
  convert h.2 using 1
  · apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    simp only [Fd, c]
    push_cast
    ring

/-- The same first variation, stated in the Hilbert completions of the conformal family:
`d/du ⟨f,g⟩_u = ⟨f, M_Φ g⟩_u` with `M_Φ` the multiplication operator of the metric `A_u`. -/
theorem ComplexFibreSmoothWeight.conformal_inner_hasDerivAt
    (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (f g : complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤) (u₀ : ℝ) :
    HasDerivAt (fun u =>
        ⟪complexFibreLineL2Embedding C σ hSmooth L P (W.conformalArea A u) H
            ((complexFibreLineEnergySectionEquiv C σ hSmooth L P (W.conformalArea A u) H).symm f),
          complexFibreLineL2Embedding C σ hSmooth L P (W.conformalArea A u) H
            ((complexFibreLineEnergySectionEquiv C σ hSmooth L P (W.conformalArea A u) H).symm g)⟫_ℂ)
      (⟪complexFibreLineL2Embedding C σ hSmooth L P (W.conformalArea A u₀) H
            ((complexFibreLineEnergySectionEquiv C σ hSmooth L P (W.conformalArea A u₀) H).symm f),
          W.l2Mul P (W.conformalArea A u₀) H
            (complexFibreLineL2Embedding C σ hSmooth L P (W.conformalArea A u₀) H
              ((complexFibreLineEnergySectionEquiv C σ hSmooth L P (W.conformalArea A u₀) H).symm g))⟫_ℂ)
      u₀ := by
  rw [W.inner_l2Mul_coe P (W.conformalArea A u₀) H]
  simp only [complexFibreLineL2Embedding_inner, LinearEquiv.apply_symm_apply]
  exact W.conformal_pairing_hasDerivAt P A H f g u₀

end ArithCoh.Archimedean
