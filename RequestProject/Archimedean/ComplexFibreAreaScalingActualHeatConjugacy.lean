module

public import RequestProject.Archimedean.ComplexFibreAreaScalingActualHeatEigen
public import RequestProject.Archimedean.HilbertBasisContinuousMapExt
public import RequestProject.Archimedean.ComplexFibreAreaScalingTransportedHeat

/-!
# Genuine geometric cA heat-semigroup conjugacy

On the literal completed degree-zero line spaces E_A and E_(cA),
the actual constructed cA heat uses its *own* compact-resolvent
Hilbert basis. It is NOT definitionally the transported-basis
multiplier from the original A.

The imported cross-basis spectral theorem proves the actual cA heat
action on EVERY vector U_c B_A(i). A genuine infinite-Hilbert-basis
uniqueness theorem then gives an equality of bounded operators.
Finally, the separately verified unitary conjugacy and time-scaling
lemmas yield H_(cA)(t) U_c = U_c H_A(t/c).

No arbitrary equivalence of eigenbasis indices, supplied heat
identification, Quillen metric, GAGA or Mumford assumption occurs.
This is still a degree-zero operator theorem; identifying trace-class
and determinant-line metrics is a separate step.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped Topology InnerProductSpace NNReal

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance actualHeatConjugacyPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale C σ hSmooth L A c hc
local notation "E1" => ComplexFibreLineL2 C σ hSmooth L P A1 H
local notation "B0" => complexFibreIntegratedResolventHilbertBasis C σ hSmooth L P A H
local notation "BT" => complexFibreAreaScaleTransportedResolventHilbertBasis
  C σ hSmooth L P A H c hc
local notation "U" => complexFibreLineL2AreaScaleUnitary C σ hSmooth L P A H c hc
local notation "I0" => ComplexFibreIntegratedResolventBasisIndex C σ hSmooth L P A H
local notation "ev0" => complexFibreIntegratedResolventBasisLaplacianEigenvalue
  C σ hSmooth L P A H

/-- Positive c induces an explicit nonnegative real spectral factor.
The proof uses positivity of the actual density scale and original
Laplacian eigenvalue nonnegativity, not a supplied cA spectrum. -/
theorem complexFibreAreaScaleInvEv_nonneg (i : I0) :
    0 ≤ c⁻¹ * ev0 i :=
  mul_nonneg (inv_nonneg.mpr hc.le)
    (complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg
      C σ hSmooth L P A H i)

/-- The previously defined ACTUAL cA geometric heat equals the diagonal
multiplier on the separate, now-kernel-checked transported basis.
Comparison is proved on each vector of that complete Hilbert basis,
not by identifying the original/scaled spectral index types. -/
theorem complexFibreIntegratedHeatNNReal_areaScale_eq_transported
    (t : ℝ≥0) :
    complexFibreIntegratedHeatNNReal C σ hSmooth L P A1 H t =
      hilbertBasisDiagonalHeat BT (fun i => c⁻¹ * ev0 i)
        (complexFibreAreaScaleInvEv_nonneg C σ hSmooth L P A H c hc) t := by
  apply continuousLinearMap_eq_of_hilbertBasis BT
  intro i
  calc
    complexFibreIntegratedHeatNNReal C σ hSmooth L P A1 H t (BT i) =
      (Real.exp (-(t : ℝ) * (c⁻¹ * ev0 i)) : ℂ) • BT i :=
        complexFibreIntegratedHeatNNReal_scaled_transportBasis
          C σ hSmooth L P A H c hc i t
    _ = hilbertBasisDiagonalHeat BT (fun j => c⁻¹ * ev0 j)
          (complexFibreAreaScaleInvEv_nonneg C σ hSmooth L P A H c hc)
          t (BT i) :=
      (hilbertBasisDiagonalHeat_apply_basis BT (fun j => c⁻¹ * ev0 j)
        (complexFibreAreaScaleInvEv_nonneg C σ hSmooth L P A H c hc) t i).symm

/-- The ACTUAL constructed scaled heat satisfies exact operator
conjugacy with the original geometric heat at rescaled nonnegative
time. No separate hscale field or second assumed heat family. -/
theorem complexFibreIntegratedHeatNNReal_areaScale_conjugacy_apply
    (t : ℝ≥0) (f : E1) :
    complexFibreIntegratedHeatNNReal C σ hSmooth L P A1 H t f =
      U (complexFibreIntegratedHeatNNReal C σ hSmooth L P A H
        (t * (⟨c⁻¹, (inv_pos.mpr hc).le⟩ : ℝ≥0)) ((U).symm f)) := by
  let hnew : ∀ i : I0, 0 ≤ c⁻¹ * ev0 i :=
    complexFibreAreaScaleInvEv_nonneg C σ hSmooth L P A H c hc
  let hold : ∀ i : I0, 0 ≤ ev0 i :=
    complexFibreIntegratedResolventBasisLaplacianEigenvalue_nonneg C σ hSmooth L P A H
  calc
    complexFibreIntegratedHeatNNReal C σ hSmooth L P A1 H t f =
      hilbertBasisDiagonalHeat BT (fun i => c⁻¹ * ev0 i) hnew t f := by
        exact congrArg (fun T : E1 →L[ℂ] E1 => T f)
          (complexFibreIntegratedHeatNNReal_areaScale_eq_transported
            C σ hSmooth L P A H c hc t)
    _ = U (hilbertBasisDiagonalHeat B0
        (fun i => c⁻¹ * ev0 i) hnew t ((U).symm f)) :=
      hilbertBasisDiagonalHeat_conjugacy_of_unitary
        B0 U (fun i => c⁻¹ * ev0 i) hnew t f
    _ = U (complexFibreIntegratedHeatNNReal C σ hSmooth L P A H
        (t * (⟨c⁻¹, (inv_pos.mpr hc).le⟩ : ℝ≥0)) ((U).symm f)) := by
      rw [hilbertBasisDiagonalHeat_scale_eigenvalues
        B0 ev0 hold c⁻¹ (inv_pos.mpr hc).le t]
      rfl

end ArithCoh.Archimedean
