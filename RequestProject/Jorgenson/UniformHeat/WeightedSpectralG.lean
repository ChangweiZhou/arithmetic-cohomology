module

public import RequestProject.Jorgenson.ForwardJorgensonWeightedSpectralTrace
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedSpectralIdentification
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedKernelSemigroup
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedRange
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum

/-!
# The weighted spectral trace for arbitrary envelope data

`spectral_sum_diagonal` of `ForwardJorgensonWeightedSpectralTrace`, on the Volterra window of an
arbitrary `FrozenEnvelopeData` (not the chosen one).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Metric
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions InnerProductSpace

namespace ArithCoh.Archimedean.UHG

set_option synthInstance.maxHeartbeats 400000

variable {K : Type} [Field K] [NumberField K]
  {C : ProjectiveFlatRelativeCurve K} {σ : K →+* ℂ}
  {hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)} {L : C.X.Modules}

local instance genWeightedSpectralPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local instance genWeightedSpectralIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μc" => finiteChartPlaneMeasure P.frames
local notation "F" => Lp ℂ 2 μc
local notation "Left" =>
  ContinuousLinearMap.comp (complexFibreFiniteChartSynthesis C σ hSmooth L P A H)
    (finiteChartPlaneL2ToArray P.frames)
local notation "Right" =>
  ContinuousLinearMap.comp (finiteChartPlaneL2FromArray P.frames)
    (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H)

/-! ### The weighted spectral trace -/

local notation "S" => complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H ED
local notation "Op" => complexFibreFrozenCorrectedOperator C σ hSmooth L P A H ED
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED
local notation "I" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "Bs" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "eigenvalue" => complexFibreIntegratedResolventBasisLaplacianEigenvalue C σ hSmooth L P A H
local notation "Heat" => complexFibreIntegratedHeatReal C σ hSmooth L P A H

/-- The weighted counted kernel `φ̃(x) Hcorr(t,x,y)` as a Schur operator. -/
def _root_.ArithCoh.Archimedean.ComplexFibreSmoothWeight.weightedSchurG (W : ComplexFibreSmoothWeight C σ hSmooth L)
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) : L2SchurKernel μc μc :=
  (S t ht htτ).leftMul (fun x => ((W.plane P x : ℝ) : ℂ))
    (Complex.measurable_ofReal.comp (W.plane_measurable P)) W.bound W.bound_nonneg
    (W.norm_plane_le P)

theorem complexFibreFrozenCorrected_rangeG (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    ((Right).comp Left).comp (S t ht htτ).operator = (S t ht htτ).operator := by
  rw [← complexFibreFrozenCountedProjection_eq_analysis_synthesis C σ hSmooth L P A H]
  exact complexFibreFrozenCountedProjection_corrected C σ hSmooth L P A H ED t ht htτ

theorem _root_.ArithCoh.Archimedean.ComplexFibreSmoothWeight.weightedSchur_operatorG
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    ((Right).comp (W.l2Mul P A H)).comp ((Left).comp (S t ht htτ).operator) =
      (W.weightedSchurG P A H ED t ht htτ).operator := by
  apply ContinuousLinearMap.ext
  intro u
  have h1 : (Right) (W.l2Mul P A H ((Left) ((S t ht htτ).operator u))) =
      W.planeMul P ((S t ht htτ).operator u) := by
    have h := congrArg (fun T : E →L[ℂ] F => T ((Left) ((S t ht htτ).operator u)))
      (W.right_l2Mul P A H)
    have hr := congrArg (fun T : F →L[ℂ] F => T u) (complexFibreFrozenCorrected_rangeG P A H ED t ht htτ)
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

theorem _root_.ArithCoh.Archimedean.ComplexFibreSmoothWeight.weightedSchur_kernel_memLpG
    (W : ComplexFibreSmoothWeight C σ hSmooth L) (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ) :
    MemLp (Function.uncurry (W.weightedSchurG P A H ED t ht htτ).kernel) 2 ((μc).prod μc) := by
  apply L2SchurKernel.leftMul_memLp
  rw [complexFibreFrozenCorrectedCountedSchur_kernel]
  exact (complexFibreFrozenCorrectedCountedKernel_memLp_two_and_square_bound C σ hSmooth L P A H ED t ht htτ).1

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
theorem _root_.ArithCoh.Archimedean.ComplexFibreSmoothWeight.spectral_sum_diagonalG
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
  let Sφ := W.weightedSchurG P A H ED t ht htτ
  let St := S t ht htτ
  have hSφ := W.weightedSchur_kernel_memLpG P A H ED t ht htτ
  have hSt : MemLp (Function.uncurry St.kernel) 2 ((μc).prod μc) := by
    change MemLp (Function.uncurry (S t ht htτ).kernel) 2 _
    rw [complexFibreFrozenCorrectedCountedSchur_kernel]
    exact (complexFibreFrozenCorrectedCountedKernel_memLp_two_and_square_bound C σ hSmooth L P A H ED t ht htτ).1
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
    have hop := W.weightedSchur_operatorG P A H ED t ht htτ
    have hv : (Bmap.comp Amap) (Bs i) = Op t (W.l2Mul P A H (Op t (Bs i))) := by
      rw [complexFibreFrozenCorrectedOperator_eq_counted_comp C σ hSmooth L P A H ED t ht htτ]
      change (Left) (St.operator (Sφ.operator ((Right) (Bs i)))) = _
      rw [← hop]
      rfl
    rw [hv, complexFibreFrozenCorrectedOperator_eq_integratedHeat C σ hSmooth L P A H ED ht htτ,
      complexFibreFrozenCorrectedOperator_eq_integratedHeat C σ hSmooth L P A H ED ht htτ,
      inner_complexFibreIntegratedHeatReal_basis P A H t ht.le,
      complexFibreIntegratedHeatReal_basis P A H t ht.le, map_smul, inner_smul_right, ← mul_assoc,
      ← Complex.ofReal_mul, ← Real.exp_add]
    congr 3
    rw [ht_def]
    ring
  -- F side: A ∘ B = Sφ ∘ St
  have hAB : Amap.comp Bmap = Sφ.operator.comp St.operator := by
    have hr := complexFibreFrozenCorrected_rangeG P A H ED t ht htτ
    apply ContinuousLinearMap.ext
    intro u
    have hu := congrArg (fun T : F →L[ℂ] F => T u) hr
    simp only [ContinuousLinearMap.comp_apply] at hu ⊢
    exact congrArg Sφ.operator hu
  have hF := Sφ.product_diagonal_spatial_integral St b hSφ hSt
  have hdiag : (fun x => Sφ.spatialProductKernel St x x) =
      fun x => ((W.plane P x : ℝ) : ℂ) * Hcorr T x x := by
    funext x
    have hhalf := complexFibreFrozenCorrectedCountedKernel_diagonal_half_time C σ hSmooth L P A H ED hT hTτ x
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


end ArithCoh.Archimedean.UHG
