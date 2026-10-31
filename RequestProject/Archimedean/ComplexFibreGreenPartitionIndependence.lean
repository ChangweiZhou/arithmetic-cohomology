module

public import RequestProject.Archimedean.ComplexFibreGlobalAreaChartIntegral
public import RequestProject.Archimedean.ComplexFibreGlobalAreaPositive
public import RequestProject.Archimedean.ComplexFibreMultiplicativeGreen
public import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacianGerm
public import RequestProject.Archimedean.ComplexFibreScalarPositiveKernel
public import RequestProject.Archimedean.ComplexFibreScalarRealMeanZeroCorrection

/-!
# Partition independence of the area measure and of the Green function G_A
(roadmap M5(g), arch lane)

For two finite frame partitions `P`, `Q` and one smooth area density `A`:

* `arakelovGlobalAreaMeasure_partition_independent`: the global area measure
  `complexFibreGlobalAreaMeasure … P A` does not depend on `P` (any line `L`).
  Proof: on each chart source the single-chart collapse
  `complexFibreGlobalAreaMeasure_chart_setIntegral` gives a `P`-free value, and
  the chart sources of `P` cover the fibre.
* `arakelovSmoothScalar_eq_zero_of_faltingsLaplacian`: a smooth scalar with zero
  Faltings Laplacian and zero mean vanishes (actual L2 kernel = constants, plus
  injectivity of the smooth-to-L2 map; preconnectedness explicit).
* The chosen smooth correction, the mean of the cutoff logarithm, the log regular
  part, the normalized log potential and the multiplicative Green function are all
  literally equal for `P` and `Q`. No normalization is needed: the defining
  equations are `P`-free once the measure is, and the correction is pinned by
  zero mean.

`P` still enters the *types* of the L2 spaces and of the positive operator (these
are built on `Lp ℂ 2 μ_P` and on the form L2 space of `P`); only the values of
the Green objects are shown to be `P`-independent here.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set Filter
open ArithCoh.Curves
open scoped Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local instance arakelovGreenPartitionPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ
local instance arakelovGreenPartitionPointMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) := borel (ComplexRationalPoint C σ)
local instance arakelovGreenPartitionPointBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

section AreaMeasure

variable (L : C.X.Modules)

/-- The global area measure is independent of the finite frame partition. -/
theorem arakelovGlobalAreaMeasure_partition_independent
    (P Q : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth L) :
    complexFibreGlobalAreaMeasure C σ hSmooth L P A =
      complexFibreGlobalAreaMeasure C σ hSmooth L Q A := by
  classical
  have hcover : (⋃ i : P.frames,
      (complexFibreLineFrameChart C σ hSmooth L i.val).source) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨i, hi, hp⟩ := P.cover p
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hp⟩
  refine Measure.ext_of_iUnion_eq_univ hcover (fun i => ?_)
  ext T hT
  rw [Measure.restrict_apply hT, Measure.restrict_apply hT]
  have hS : MeasurableSet (T ∩ (complexFibreLineFrameChart C σ hSmooth L i.val).source) :=
    hT.inter (complexFibreLineFrameChart C σ hSmooth L i.val).open_source.measurableSet
  have hSj : T ∩ (complexFibreLineFrameChart C σ hSmooth L i.val).source ⊆
      (complexFibreLineFrameChart C σ hSmooth L i.val).source := inter_subset_right
  have hP := complexFibreGlobalAreaMeasure_chart_setIntegral C σ hSmooth L P A
    (fun _ => (1 : ℂ)) continuous_const i.val _ hS hSj
  have hQ := complexFibreGlobalAreaMeasure_chart_setIntegral C σ hSmooth L Q A
    (fun _ => (1 : ℂ)) continuous_const i.val _ hS hSj
  have h := hP.trans hQ.symm
  rw [setIntegral_const, setIntegral_const] at h
  have hreal := congrArg Complex.re h
  simp only [Complex.real_smul, mul_one, Complex.ofReal_re] at hreal
  rw [measureReal_def, measureReal_def] at hreal
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth L P A
  letI := complexFibreGlobalAreaMeasure_isFiniteMeasure C σ hSmooth L Q A
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hreal

end AreaMeasure

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf

variable (P Q : ComplexFibreFiniteFramePartition C σ hSmooth
    (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (hConnected : PreconnectedSpace (ComplexRationalPoint C σ))

include hConnected in
/-- A smooth scalar with zero Faltings Laplacian and zero mean is zero. -/
theorem arakelovSmoothScalar_eq_zero_of_faltingsLaplacian
    (w : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hw : complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A w = 0)
    (h0 : (∫ p, w.val p ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) = 0) :
    w = 0 := by
  rcases isEmpty_or_nonempty (ComplexRationalPoint C σ) with he | ⟨⟨q⟩⟩
  · exact Subtype.ext (funext fun p => isEmptyElim p)
  have h2 : (2 / (Real.pi : ℂ)) ≠ 0 :=
    div_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hΔ : complexFibreSmoothScalarLaplacian C σ hSmooth A w = 0 := by
    have h := hw
    rw [complexFibreSmoothScalarFaltingsLaplacian] at h
    exact (smul_eq_zero.mp h).resolve_left h2
  have hg := (complexFibreScalarPositiveDbar C σ hSmooth P A).mem_graph
    ⟨complexFibreSmoothScalarToAreaL2 C σ hSmooth P A w,
      complexFibreSmoothScalarToAreaL2_mem_positiveDbarDomain C σ hSmooth P A w⟩
  rw [complexFibreScalarPositiveDbar_smooth_laplacian C σ hSmooth P A w, hΔ, map_zero] at hg
  obtain ⟨c, hc⟩ :=
    (complexFibreScalarPositiveDbar_graph_zero_iff_constant C σ hSmooth P A hConnected _).mp hg
  have hwc : w = complexFibreSmoothScalarConstant C σ hSmooth c :=
    complexFibreSmoothScalarToAreaL2_injective C σ hSmooth P A hc
  have hV : ((Measure.real (complexFibreGlobalAreaMeasure C σ hSmooth O P A) univ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr
      (complexFibreGlobalAreaMeasure_real_univ_ne_zero C σ hSmooth O P A q)
  have hc0 : c = 0 := by
    rw [hwc] at h0
    change (∫ _ : ComplexRationalPoint C σ, c ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) = 0
      at h0
    rw [integral_const, Complex.real_smul] at h0
    exact (mul_eq_zero.mp h0).resolve_left hV
  rw [hwc, hc0]
  exact Subtype.ext (funext fun _ => rfl)

variable (q : ComplexRationalPoint C σ)

/-- The mean of the cutoff logarithm is partition independent. -/
theorem arakelovCutoffNegLogMean_partition_independent :
    complexFibreCutoffNegLogMean C σ hSmooth P A q =
      complexFibreCutoffNegLogMean C σ hSmooth Q A q := by
  unfold complexFibreCutoffNegLogMean
  rw [arakelovGlobalAreaMeasure_partition_independent C σ hSmooth O P Q A]

/-- The mean-zero forcing −1/V − (residual) is partition independent. -/
theorem arakelovCanonicalLogMeanZeroForcing_partition_independent :
    complexFibreCanonicalLogMeanZeroForcing C σ hSmooth P A q =
      complexFibreCanonicalLogMeanZeroForcing C σ hSmooth Q A q := by
  unfold complexFibreCanonicalLogMeanZeroForcing
  rw [arakelovGlobalAreaMeasure_partition_independent C σ hSmooth O P Q A]

/-- The chosen (Classical.choose) smooth correction is partition independent:
both choices solve the same pointwise equation with zero mean. -/
theorem arakelovChosenLogSmoothCorrection_partition_independent :
    complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q =
      complexFibreChosenLogSmoothCorrection C σ hSmooth Q A hConnected q := by
  have hLP := complexFibreChosenLogSmoothCorrection_laplacian C σ hSmooth P A hConnected q
  have hLQ := complexFibreChosenLogSmoothCorrection_laplacian C σ hSmooth Q A hConnected q
  rw [arakelovCanonicalLogMeanZeroForcing_partition_independent C σ hSmooth P Q A q] at hLP
  have hw : complexFibreSmoothScalarFaltingsLaplacian C σ hSmooth A
      (complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q -
        complexFibreChosenLogSmoothCorrection C σ hSmooth Q A hConnected q) = 0 := by
    have hadd := complexFibreSmoothScalarFaltingsLaplacian_add C σ hSmooth A
      (complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q -
        complexFibreChosenLogSmoothCorrection C σ hSmooth Q A hConnected q)
      (complexFibreChosenLogSmoothCorrection C σ hSmooth Q A hConnected q)
    rw [sub_add_cancel, hLP, hLQ] at hadd
    exact (add_eq_right.mp hadd.symm)
  have hPi : Integrable
      (complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q).val
      (complexFibreGlobalAreaMeasure C σ hSmooth O P A) :=
    complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
      (complexFibreSmoothScalar_continuous C σ hSmooth _)
  have hQi : Integrable
      (complexFibreChosenLogSmoothCorrection C σ hSmooth Q A hConnected q).val
      (complexFibreGlobalAreaMeasure C σ hSmooth O P A) :=
    complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
      (complexFibreSmoothScalar_continuous C σ hSmooth _)
  have hQ0 : (∫ p, (complexFibreChosenLogSmoothCorrection C σ hSmooth Q A hConnected q).val p
      ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) = 0 := by
    rw [arakelovGlobalAreaMeasure_partition_independent C σ hSmooth O P Q A]
    exact complexFibreChosenLogSmoothCorrection_integral C σ hSmooth Q A hConnected q
  have h0 : (∫ p, (complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q -
      complexFibreChosenLogSmoothCorrection C σ hSmooth Q A hConnected q).val p
      ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) = 0 := by
    change (∫ p, ((complexFibreChosenLogSmoothCorrection C σ hSmooth P A hConnected q).val p -
      (complexFibreChosenLogSmoothCorrection C σ hSmooth Q A hConnected q).val p)
      ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) = 0
    rw [integral_sub hPi hQi, hQ0,
      complexFibreChosenLogSmoothCorrection_integral C σ hSmooth P A hConnected q, sub_zero]
  exact sub_eq_zero.mp
    (arakelovSmoothScalar_eq_zero_of_faltingsLaplacian C σ hSmooth P A hConnected _ hw h0)

/-- The smooth log regular part is partition independent. -/
theorem arakelovLogRegularPart_partition_independent :
    complexFibreLogRegularPart C σ hSmooth P A hConnected q =
      complexFibreLogRegularPart C σ hSmooth Q A hConnected q := by
  unfold complexFibreLogRegularPart
  rw [arakelovChosenLogSmoothCorrection_partition_independent C σ hSmooth P Q A hConnected q,
    arakelovCutoffNegLogMean_partition_independent C σ hSmooth P Q A q]

/-- The normalized log potential g_A(q, ·) is partition independent. -/
theorem arakelovNormalizedLogPotential_partition_independent :
    complexFibreNormalizedLogPotential C σ hSmooth P A hConnected q =
      complexFibreNormalizedLogPotential C σ hSmooth Q A hConnected q := by
  funext p
  unfold complexFibreNormalizedLogPotential
  rw [arakelovLogRegularPart_partition_independent C σ hSmooth P Q A hConnected q]

/-- **M5(g).** The multiplicative Green function G_A(q, ·) on X_σ is literally
independent of the frame partition. No normalization is needed. -/
theorem arakelovMultiplicativeGreen_partition_independent :
    complexFibreMultiplicativeGreen C σ hSmooth P A hConnected q =
      complexFibreMultiplicativeGreen C σ hSmooth Q A hConnected q := by
  funext p
  unfold complexFibreMultiplicativeGreen
  rw [arakelovNormalizedLogPotential_partition_independent C σ hSmooth P Q A hConnected q]

end ArithCoh.Archimedean
