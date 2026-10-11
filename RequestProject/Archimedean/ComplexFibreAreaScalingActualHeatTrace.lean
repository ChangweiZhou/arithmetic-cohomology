module

public import RequestProject.Archimedean.HilbertBasisHeatTraceCyclic
public import RequestProject.Archimedean.ComplexFibreAreaScalingActualHeatConjugacy
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatSpectralSummability
public import RequestProject.Archimedean.ComplexFibreIntegratedHeatProductSpatialTrace

/-!
# Trace equality for the ACTUAL geometric heat under constant area scaling

The source geometric heat H_A and the scaled geometric heat H_(cA) are
already constructed, and their exact operator conjugacy and complete
transported basis U_c B_A have been kernel-checked in M2.

Two Hilbert bases of the cA space have genuinely DIFFERENT index types.
We prove the heat trace equality from the repository's existing
Hilbert--Schmidt cyclic-product diagonal identity applied to the one
actual cA heat operator at HALF TIME. Both square summability inputs
are furnished by the genuine original and scaled spectral heat producers.

No external Schatten/trace-class axiom, independently supplied cA
spectrum, index equivalence or geometric heat assumption is introduced.
The mathematical content is
  sum_{j in I_(cA)} exp(-t lambda_(cA,j))
    = sum_{i in I_A} exp(-t lambda_(A,i)/c), t>0.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace NNReal

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance actualAreaHeatTracePointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "E1" => ComplexFibreLineL2 C σ hSmooth L P A1 H
local notation "I0" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "I1" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A1 H
local notation "BT" => complexFibreAreaScaleTransportedResolventHilbertBasis
  C σ hSmooth L P A H c hc
local notation "B1" => complexFibreIntegratedResolventHilbertBasis
  C σ hSmooth L P A1 H
local notation "ev0" => complexFibreIntegratedResolventBasisLaplacianEigenvalue
  C σ hSmooth L P A H
local notation "ev1" => complexFibreIntegratedResolventBasisLaplacianEigenvalue
  C σ hSmooth L P A1 H
local notation "Heat1" => complexFibreIntegratedHeatReal C σ hSmooth L P A1 H

/-- A full-time heat weight is the squared norm of the actual cA heat
at half time on a TRANSPORTED original eigenvector; this uses the
checked cross-basis geometric heat action, not a modeled heat operator. -/
theorem complexFibreAreaScaleHeat_halfTime_transport_norm_sq
    (t : ℝ) (ht : 0 ≤ t) (i : I0) :
    ‖Heat1 (t / 2) (BT i)‖ ^ 2 =
      Real.exp (-(t * c⁻¹) * ev0 i) := by
  have hhalf : 0 ≤ t / 2 := div_nonneg ht (by norm_num)
  change ‖complexFibreIntegratedHeatNNReal C σ hSmooth L P A1 H
    (Real.toNNReal (t / 2)) (BT i)‖ ^ 2 = _
  rw [complexFibreIntegratedHeatNNReal_scaled_transportBasis
    C σ hSmooth L P A H c hc i (Real.toNNReal (t / 2)),
    norm_smul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _), (BT).orthonormal.norm_eq_one, mul_one,
    pow_two, ← Real.exp_add, Real.coe_toNNReal (t / 2) hhalf]
  congr 1
  ring

/-- The actual scaled cA heat is square-summable at half time when
evaluated on the TRANSPORTED complete eigenbasis, because its
coefficients are the original already summable heat coefficients at
time t/c. No Hilbert--Schmidt or trace premise is added. -/
theorem complexFibreAreaScaleHeat_halfTime_transport_square_summable
    (t : ℝ) (ht : 0 < t) :
    Summable (fun i : I0 => ‖Heat1 (t / 2) (BT i)‖ ^ 2) := by
  have hscale : 0 < t * c⁻¹ := mul_pos ht (inv_pos.mpr hc)
  have hs := (complexFibreIntegratedHeatReal_spectral_summable_and_bound
    C σ hSmooth L P A H hscale).1
  simpa only [complexFibreAreaScaleHeat_halfTime_transport_norm_sq
    C σ hSmooth L P A H c hc t ht.le] using hs

/-- On a transported vector, the ORIGINAL scaled heat operator's
diagonal coefficient is the actual scaled spectral exponential.
No identification of I0 and I1 occurs. -/
theorem complexFibreAreaScaleHeat_transport_diagonal
    (t : ℝ) (ht : 0 ≤ t) (i : I0) :
    inner ℂ (BT i) (Heat1 t (BT i)) =
      (Real.exp (-(t * c⁻¹) * ev0 i) : ℂ) := by
  change inner ℂ (BT i)
    (complexFibreIntegratedHeatNNReal C σ hSmooth L P A1 H
      (Real.toNNReal t) (BT i)) = _
  rw [complexFibreIntegratedHeatNNReal_scaled_transportBasis
    C σ hSmooth L P A H c hc i (Real.toNNReal t),
    inner_smul_right, inner_self_eq_norm_sq_to_K,
    (BT).orthonormal.norm_eq_one, Complex.ofReal_one, one_pow, mul_one,
    Real.coe_toNNReal t ht]
  congr 1
  ring

/-- Full spectral heat trace comparison for the LITERAL rescaled
complex-curve Laplacian (not a modeled eigenvalue list).

Both independent basis-index sets are kept intact. The existing
Hilbert--Schmidt cyclic-square theorem implies equality of two
absolutely convergent heat diagonals, and the existing spectral heat
producer evaluates those diagonals on each of the two bases. -/
theorem complexFibreIntegratedHeatReal_actual_areaScale_trace
    (t : ℝ) (ht : 0 < t) :
    (∑' j : I1, Real.exp (-t * ev1 j)) =
      ∑' i : I0, Real.exp (-(t * c⁻¹) * ev0 i) := by
  let T : E1 →L[ℂ] E1 := Heat1 (t / 2)
  have hhalf : 0 ≤ t / 2 := (div_pos ht (by norm_num)).le
  have hBT : Summable (fun i : I0 => ‖T (BT i)‖ ^ 2) :=
    complexFibreAreaScaleHeat_halfTime_transport_square_summable
      C σ hSmooth L P A H c hc t ht
  have hB1 : Summable (fun j : I1 => ‖T (B1 j)‖ ^ 2) :=
    (complexFibreIntegratedHeatReal_halfTime_square_summable
      C σ hSmooth L P A1 H ht).1
  have hcyclic := (complexHilbertBasis_square_diagonal_independent
    BT B1 T hBT hB1).2.2
  have hTtwo : T.comp T = Heat1 t := by
    dsimp only [T]
    simpa only [add_halves] using
      (complexFibreIntegratedHeatReal_add
        C σ hSmooth L P A1 H hhalf hhalf).symm
  rw [hTtwo] at hcyclic
  have hB1Coeff (j : I1) :
      inner ℂ (B1 j) (Heat1 t (B1 j)) =
        (Real.exp (-t * ev1 j) : ℂ) :=
    complexFibreIntegratedHeatReal_basis_diagonal_coefficient
      C σ hSmooth L P A1 H ht.le j
  have hBTCoeff (i : I0) :
      inner ℂ (BT i) (Heat1 t (BT i)) =
        (Real.exp (-(t * c⁻¹) * ev0 i) : ℂ) :=
    complexFibreAreaScaleHeat_transport_diagonal
      C σ hSmooth L P A H c hc t ht.le i
  have hComplex :
      (∑' j : I1, (Real.exp (-t * ev1 j) : ℂ)) =
        ∑' i : I0, (Real.exp (-(t * c⁻¹) * ev0 i) : ℂ) := by
    calc
      _ = ∑' j : I1, inner ℂ (B1 j) (Heat1 t (B1 j)) :=
        tsum_congr (fun j => (hB1Coeff j).symm)
      _ = ∑' i : I0, inner ℂ (BT i) (Heat1 t (BT i)) := hcyclic.symm
      _ = _ := tsum_congr hBTCoeff
  have hsum1 : Summable (fun j : I1 => Real.exp (-t * ev1 j)) :=
    (complexFibreIntegratedHeatReal_spectral_summable_and_bound
      C σ hSmooth L P A1 H ht).1
  have hsum0 : Summable (fun i : I0 =>
      Real.exp (-(t * c⁻¹) * ev0 i)) :=
    (complexFibreIntegratedHeatReal_spectral_summable_and_bound
      C σ hSmooth L P A H (mul_pos ht (inv_pos.mpr hc))).1
  apply Complex.ofReal_injective
  calc
    ((∑' j : I1, Real.exp (-t * ev1 j) : ℝ) : ℂ) =
        ∑' j : I1, (Real.exp (-t * ev1 j) : ℂ) :=
      (Complex.ofRealCLM.hasSum hsum1.hasSum).tsum_eq.symm
    _ = ∑' i : I0, (Real.exp (-(t * c⁻¹) * ev0 i) : ℂ) :=
      hComplex
    _ = ((∑' i : I0, Real.exp (-(t * c⁻¹) * ev0 i) : ℝ) : ℂ) :=
      (Complex.ofRealCLM.hasSum hsum0.hasSum).tsum_eq

end ArithCoh.Archimedean
