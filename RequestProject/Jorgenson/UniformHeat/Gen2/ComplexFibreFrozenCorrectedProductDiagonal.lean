module

public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedRange
public import RequestProject.Archimedean.FiniteChartPlaneCountableHilbertBasis
public import RequestProject.Archimedean.HilbertBasisCyclicProductDiagonal
public import RequestProject.Archimedean.HeatKernelSchurProductDiagonal
public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedProductDiagonal
public import RequestProject.Jorgenson.UniformHeat.Gen.Base
public import RequestProject.Jorgenson.UniformHeat.Gen2.Base
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCarrier
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenCorrectedRange
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualArrayTime
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolvent
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualResolventEntries
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenResidualSeriesContinuity
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrection
public import RequestProject.Jorgenson.UniformHeat.Gen.ComplexFibreFrozenVolterraCorrectionOperator
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Jorgenson.UniformHeat.Gen2.ComplexFibreFrozenResidualResolvent

/-! The genuine original corrected two-time product has the same basis
diagonal sum as the counted product in the reversed cyclic order. The
actual left-range identity removes each intervening coordinate projection.
All square sums and bounds are derived from the literal counted kernels;
no orthogonality, heat identification, or semigroup identity is used. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.UHG.L

private theorem boundedRangeTransport_product_diagonal
    {ι κ E₀ F₀ : Type*}
    [NormedAddCommGroup E₀] [InnerProductSpace ℂ E₀] [CompleteSpace E₀]
    [NormedAddCommGroup F₀] [InnerProductSpace ℂ F₀] [CompleteSpace F₀]
    (e : HilbertBasis ι ℂ E₀) (f : HilbertBasis κ ℂ F₀)
    (a : F₀ →L[ℂ] E₀) (b : E₀ →L[ℂ] F₀) (s t : F₀ →L[ℂ] F₀)
    {cs ct : ℝ}
    (hs : Summable (fun j => ‖s (f j)‖^2))
    (ht : Summable (fun j => ‖t (f j)‖^2))
    (hsBound : (∑' j, ‖s (f j)‖^2) ≤ cs)
    (htBound : (∑' j, ‖t (f j)‖^2) ≤ ct)
    (hsRange : (b.comp a).comp s = s)
    (htRange : (b.comp a).comp t = t) :
    Summable (fun i => ‖inner ℂ (e i)
      (((a.comp (s.comp b)).comp (a.comp (t.comp b))) (e i))‖) ∧
      Summable (fun j => ‖inner ℂ (f j) ((t.comp s) (f j))‖) ∧
      (∑' i, inner ℂ (e i)
        (((a.comp (s.comp b)).comp (a.comp (t.comp b))) (e i))) =
        (∑' j, inner ℂ (f j) ((t.comp s) (f j))) ∧
      (∑' i, ‖inner ℂ (e i)
        (((a.comp (s.comp b)).comp (a.comp (t.comp b))) (e i))‖) ≤
        (‖a‖^2 * cs + ‖b‖^2 * ct)/2 := by
  let Xmap : F₀ →L[ℂ] E₀ := a.comp s
  let Ymap : E₀ →L[ℂ] F₀ := t.comp b
  have hX := summable_norm_sq_continuousLinearMap_apply a (fun j => s (f j)) hs
  have hY := complexHilbertBasis_comp_right_square_sum e f f t b ht
  have hXbound : (∑' j, ‖Xmap (f j)‖^2) ≤ ‖a‖^2 * cs :=
    hX.2.trans (mul_le_mul_of_nonneg_left hsBound (sq_nonneg _))
  have hYbound : (∑' i, ‖Ymap (e i)‖^2) ≤ ‖b‖^2 * ct :=
    hY.2.trans (mul_le_mul_of_nonneg_left htBound (sq_nonneg _))
  have hOriginal : (a.comp (s.comp b)).comp (a.comp (t.comp b)) = Xmap.comp Ymap := by
    apply ContinuousLinearMap.ext
    intro u
    have hp : b (a (t (b u))) = t (b u) :=
      congrArg (fun T : F₀ →L[ℂ] F₀ => T (b u)) htRange
    change a (s (b (a (t (b u))))) = a (s (t (b u)))
    rw [hp]
  have hCounted : Ymap.comp Xmap = t.comp s := by
    apply ContinuousLinearMap.ext
    intro u
    have hp : b (a (s u)) = s u :=
      congrArg (fun T : F₀ →L[ℂ] F₀ => T u) hsRange
    change t (b (a (s u))) = t (s u)
    rw [hp]
  have hcyclic := complexHilbertBasis_cyclic_product_diagonal e f Ymap Xmap hY.1 hX.1
  rw [← hOriginal,hCounted] at hcyclic
  refine ⟨hcyclic.1,hcyclic.2.1,hcyclic.2.2,?_⟩
  have hXadj := complexHilbertBasis_adjoint_square_sum f e Xmap hX.1
  have hdiag := complexHilbertBasis_adjoint_product_diagonal_summable
    e Xmap.adjoint Ymap hXadj.1 hY.1
  rw [ContinuousLinearMap.adjoint_adjoint,← hOriginal] at hdiag
  apply hdiag.2.2.trans
  rw [hXadj.2]
  exact div_le_div_of_nonneg_right (add_le_add hXbound hYbound) (by norm_num)

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance correctedProductPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (ED : FrozenEnvelopeData C σ hSmooth L P A H)

local instance correctedProductIndexMeasurable : MeasurableSpace P.frames := ⊤
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "F" => Lp ℂ 2 μ
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H ED
local notation "Op" => complexFibreFrozenCorrectedOperator C σ hSmooth L P A H ED
local notation "S" => complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H ED
local notation "Hcorr" => complexFibreFrozenCorrectedCountedKernel C σ hSmooth L P A H
local notation "Left" =>
  ContinuousLinearMap.comp (complexFibreFiniteChartSynthesis C σ hSmooth L P A H)
    (finiteChartPlaneL2ToArray P.frames)
local notation "Right" =>
  ContinuousLinearMap.comp (finiteChartPlaneL2FromArray P.frames)
    (complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H)
local notation "squareBound" => complexFibreFrozenCorrectedCountedSquareBound C σ hSmooth L P A H ED

/-- The two transport norms remain in the explicit absolute-diagonal bound. -/
def complexFibreFrozenCorrectedProductDiagonalBound (s t : ℝ) : ℝ :=
  (‖Left‖^2 * squareBound s + ‖Right‖^2 * squareBound t) / 2

theorem complexFibreFrozenCorrectedOperator_product_diagonal
    (s t : ℝ) (hs : 0 < s) (hsτ : s ≤ τ) (ht : 0 < t) (htτ : t ≤ τ)
    {ι κ : Type*} (e : HilbertBasis ι ℂ E) (f : HilbertBasis κ ℂ F) :
    Summable (fun i => ‖inner ℂ (e i) (((Op s).comp (Op t)) (e i))‖) ∧
      Summable (fun j => ‖inner ℂ (f j)
        (((S t ht htτ).operator.comp (S s hs hsτ).operator) (f j))‖) ∧
      (∑' i, inner ℂ (e i) (((Op s).comp (Op t)) (e i))) =
        (∑' j, inner ℂ (f j)
          (((S t ht htτ).operator.comp (S s hs hsτ).operator) (f j))) ∧
      (∑' i, ‖inner ℂ (e i) (((Op s).comp (Op t)) (e i))‖) ≤
        complexFibreFrozenCorrectedProductDiagonalBound C σ hSmooth L P A H ED s t := by
  letI : Countable κ := finiteChartPlane_hilbertBasis_index_countable P.frames f
  obtain ⟨hSs,hSsBound⟩ := complexFibreFrozenCorrectedCountedSchur_basis_square_sum
    C σ hSmooth L P A H ED s hs hsτ f
  obtain ⟨hSt,hStBound⟩ := complexFibreFrozenCorrectedCountedSchur_basis_square_sum
    C σ hSmooth L P A H ED t ht htτ f
  have hRange_s : ((Right).comp Left).comp (S s hs hsτ).operator = (S s hs hsτ).operator := by
    rw [← complexFibreFrozenCountedProjection_eq_analysis_synthesis C σ hSmooth L P A H]
    exact complexFibreFrozenCountedProjection_corrected C σ hSmooth L P A H ED s hs hsτ
  have hRange_t : ((Right).comp Left).comp (S t ht htτ).operator = (S t ht htτ).operator := by
    rw [← complexFibreFrozenCountedProjection_eq_analysis_synthesis C σ hSmooth L P A H]
    exact complexFibreFrozenCountedProjection_corrected C σ hSmooth L P A H ED t ht htτ
  have h := boundedRangeTransport_product_diagonal e f Left Right
    (S s hs hsτ).operator (S t ht htτ).operator
    hSs.summable hSt.summable hSsBound hStBound hRange_s hRange_t
  simpa only [← complexFibreFrozenCorrectedOperator_eq_counted_comp C σ hSmooth L P A H ED s hs hsτ,
    ← complexFibreFrozenCorrectedOperator_eq_counted_comp C σ hSmooth L P A H ED t ht htτ,
    complexFibreFrozenCorrectedProductDiagonalBound] using h

/-- The original two-time operator product diagonal is the literal spatial
double integral in the reversed cyclic order. The counted basis and both
joint kernel-L2 statements are derived from the actual producers. -/
theorem complexFibreFrozenCorrectedOperator_product_spatial_diagonal
    (s t : ℝ) (hs : 0 < s) (hsτ : s ≤ τ) (ht : 0 < t) (htτ : t ≤ τ)
    {ι : Type*} (e : HilbertBasis ι ℂ E) :
    Integrable (fun x => ∫ y, Hcorr t x y * Hcorr s y x ∂μ) μ ∧
      Summable (fun i => ‖inner ℂ (e i) (((Op s).comp (Op t)) (e i))‖) ∧
      HasSum (fun i => inner ℂ (e i) (((Op s).comp (Op t)) (e i)))
        (∫ x, ∫ y, Hcorr t x y * Hcorr s y x ∂μ ∂μ) ∧
      (∑' i, ‖inner ℂ (e i) (((Op s).comp (Op t)) (e i))‖) ≤
        complexFibreFrozenCorrectedProductDiagonalBound C σ hSmooth L P A H ED s t := by
  obtain ⟨idx,hidx,⟨b⟩⟩ := exists_finiteChartPlane_countable_hilbertBasis P.frames
  letI : Countable idx := hidx
  have hbridge := complexFibreFrozenCorrectedOperator_product_diagonal
    C σ hSmooth L P A H ED s t hs hsτ ht htτ e b
  have hS : MemLp (Function.uncurry (S s hs hsτ).kernel) 2 ((μ).prod μ) := by
    rw [complexFibreFrozenCorrectedCountedSchur_kernel]
    exact (complexFibreFrozenCorrectedCountedKernel_memLp_two_and_square_bound
      C σ hSmooth L P A H ED s hs hsτ).1
  have hT : MemLp (Function.uncurry (S t ht htτ).kernel) 2 ((μ).prod μ) := by
    rw [complexFibreFrozenCorrectedCountedSchur_kernel]
    exact (complexFibreFrozenCorrectedCountedKernel_memLp_two_and_square_bound
      C σ hSmooth L P A H ED t ht htτ).1
  have hspatial := (S t ht htτ).product_diagonal_spatial_integral (S s hs hsτ) b hT hS
  simp only [L2SchurKernel.spatialProductKernel,
    complexFibreFrozenCorrectedCountedSchur_kernel] at hspatial
  refine ⟨hspatial.1,hbridge.1,?_,hbridge.2.2.2⟩
  have hsum : (∑' i, inner ℂ (e i) (((Op s).comp (Op t)) (e i))) =
      ∫ x, ∫ y, Hcorr t x y * Hcorr s y x ∂μ ∂μ :=
    hbridge.2.2.1.trans hspatial.2.2.tsum_eq
  rw [← hsum]
  exact hbridge.1.of_norm.hasSum

end ArithCoh.Archimedean.UHG.L