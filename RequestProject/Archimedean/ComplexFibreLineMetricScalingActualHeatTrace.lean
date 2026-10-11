module

public import RequestProject.Archimedean.HilbertBasisHeatTraceCyclic
public import RequestProject.Archimedean.ComplexFibreLineMetricScalingActualHeat
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatSpectralSummability
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatProductSpatialTrace

/-! Basis-independent trace equality for the actual heat under H ↦ d H.

The target heat is evaluated on its own original resolvent basis and on the
actual U-transported complete basis. The cyclic half-time-square theorem
compares the two summable diagonals. Original geometric spectral summability
supplies both bounds; the cross-basis action gives the same heat coefficients.
The two independently chosen basis index types remain intact. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace NNReal

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance actualLineMetricHeatTracePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (d : ℝ) (hd : 0 < d)

local notation "Hd" => complexFibreSmoothLineCoefficientMetricScale C σ hSmooth L H d hd
local notation "E1" => ComplexFibreLineL2 C σ hSmooth L P A Hd
local notation "I0" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "I1" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A Hd
local notation "BT" => complexFibreLineMetricScaleTransportedResolventHilbertBasis
  C σ hSmooth L P A H d hd
local notation "B1" => complexFibreIntegratedResolventHilbertBasis
  C σ hSmooth L P A Hd
local notation "ev0" => complexFibreIntegratedResolventBasisLaplacianEigenvalue
  C σ hSmooth L P A H
local notation "ev1" => complexFibreIntegratedResolventBasisLaplacianEigenvalue
  C σ hSmooth L P A Hd
local notation "Heat1" => complexFibreIntegratedHeatReal C σ hSmooth L P A Hd

/-- Full-time heat weights are the squared norms of target half-time heat
on the actual transported original basis. -/
theorem complexFibreLineMetricScaleHeat_halfTime_transport_norm_sq
    (t : ℝ) (ht : 0 ≤ t) (i : I0) :
    ‖Heat1 (t / 2) (BT i)‖ ^ 2 =
      Real.exp (-t * ev0 i) := by
  have hhalf : 0 ≤ t / 2 := div_nonneg ht (by norm_num)
  change ‖complexFibreIntegratedHeatNNReal C σ hSmooth L P A Hd
    (Real.toNNReal (t / 2)) (BT i)‖ ^ 2 = _
  rw [complexFibreIntegratedHeatNNReal_lineMetricScale_transportBasis
    C σ hSmooth L P A H d hd i (Real.toNNReal (t / 2)),
    norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), (BT).orthonormal.norm_eq_one, mul_one,
    pow_two, ← Real.exp_add, Real.coe_toNNReal (t / 2) hhalf]
  congr 1
  ring

/-- The original geometric heat summability supplies the target half-time
square summability on the transported basis at the same time. -/
theorem complexFibreLineMetricScaleHeat_halfTime_transport_square_summable
    (t : ℝ) (ht : 0 < t) :
    Summable (fun i : I0 => ‖Heat1 (t / 2) (BT i)‖ ^ 2) := by
  have hs := (complexFibreIntegratedHeatReal_spectral_summable_and_bound
    C σ hSmooth L P A H ht).1
  simpa only [complexFibreLineMetricScaleHeat_halfTime_transport_norm_sq
    C σ hSmooth L P A H d hd t ht.le] using hs

/-- Target heat has the unchanged original spectral diagonal on each
transported basis vector. -/
theorem complexFibreLineMetricScaleHeat_transport_diagonal
    (t : ℝ) (ht : 0 ≤ t) (i : I0) :
    inner ℂ (BT i) (Heat1 t (BT i)) =
      (Real.exp (-t * ev0 i) : ℂ) := by
  change inner ℂ (BT i)
    (complexFibreIntegratedHeatNNReal C σ hSmooth L P A Hd
      (Real.toNNReal t) (BT i)) = _
  rw [complexFibreIntegratedHeatNNReal_lineMetricScale_transportBasis
    C σ hSmooth L P A H d hd i (Real.toNNReal t),
    inner_smul_right, inner_self_eq_norm_sq_to_K,
    (BT).orthonormal.norm_eq_one, RCLike.ofReal_one, one_pow, mul_one,
    Real.coe_toNNReal t ht]

/-- The actual full geometric heat traces agree at each positive time.
Their separate original basis indices are retained throughout the cyclic
half-time-square comparison. -/
theorem complexFibreIntegratedHeatReal_actual_lineMetricScale_trace
    (t : ℝ) (ht : 0 < t) :
    (∑' j : I1, Real.exp (-t * ev1 j)) =
      ∑' i : I0, Real.exp (-t * ev0 i) := by
  let T : E1 →L[ℂ] E1 := Heat1 (t / 2)
  have hhalf : 0 ≤ t / 2 := (div_pos ht (by norm_num)).le
  have hBT : Summable (fun i : I0 => ‖T (BT i)‖ ^ 2) :=
    complexFibreLineMetricScaleHeat_halfTime_transport_square_summable
      C σ hSmooth L P A H d hd t ht
  have hB1 : Summable (fun j : I1 => ‖T (B1 j)‖ ^ 2) :=
    (complexFibreIntegratedHeatReal_halfTime_square_summable
      C σ hSmooth L P A Hd ht).1
  have hcyclic := (complexHilbertBasis_square_diagonal_independent
    BT B1 T hBT hB1).2.2
  have hTtwo : T.comp T = Heat1 t := by
    dsimp only [T]
    simpa only [add_halves] using
      (complexFibreIntegratedHeatReal_add
        C σ hSmooth L P A Hd hhalf hhalf).symm
  rw [hTtwo] at hcyclic
  have hB1Coeff (j : I1) :
      inner ℂ (B1 j) (Heat1 t (B1 j)) =
        (Real.exp (-t * ev1 j) : ℂ) :=
    complexFibreIntegratedHeatReal_basis_diagonal_coefficient
      C σ hSmooth L P A Hd ht.le j
  have hBTCoeff (i : I0) :
      inner ℂ (BT i) (Heat1 t (BT i)) =
        (Real.exp (-t * ev0 i) : ℂ) :=
    complexFibreLineMetricScaleHeat_transport_diagonal
      C σ hSmooth L P A H d hd t ht.le i
  have hComplex :
      (∑' j : I1, (Real.exp (-t * ev1 j) : ℂ)) =
        ∑' i : I0, (Real.exp (-t * ev0 i) : ℂ) := by
    calc
      _ = ∑' j : I1, inner ℂ (B1 j) (Heat1 t (B1 j)) :=
        tsum_congr (fun j => (hB1Coeff j).symm)
      _ = ∑' i : I0, inner ℂ (BT i) (Heat1 t (BT i)) := hcyclic.symm
      _ = _ := tsum_congr hBTCoeff
  have hsum1 : Summable (fun j : I1 => Real.exp (-t * ev1 j)) :=
    (complexFibreIntegratedHeatReal_spectral_summable_and_bound
      C σ hSmooth L P A Hd ht).1
  have hsum0 : Summable (fun i : I0 =>
      Real.exp (-t * ev0 i)) :=
    (complexFibreIntegratedHeatReal_spectral_summable_and_bound
      C σ hSmooth L P A H ht).1
  apply Complex.ofReal_injective
  calc
    ((∑' j : I1, Real.exp (-t * ev1 j) : ℝ) : ℂ) =
        ∑' j : I1, (Real.exp (-t * ev1 j) : ℂ) :=
      (Complex.ofRealCLM.hasSum hsum1.hasSum).tsum_eq.symm
    _ = ∑' i : I0, (Real.exp (-t * ev0 i) : ℂ) :=
      hComplex
    _ = ((∑' i : I0, Real.exp (-t * ev0 i) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.hasSum hsum0.hasSum).tsum_eq

end ArithCoh.Archimedean
