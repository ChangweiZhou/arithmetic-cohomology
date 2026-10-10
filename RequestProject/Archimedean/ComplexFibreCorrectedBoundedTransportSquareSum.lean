module

public import RequestProject.Archimedean.ComplexFibreFrozenCorrectedCountedSquareSum
public import RequestProject.Archimedean.FiniteChartPlaneCountableHilbertBasis
public import RequestProject.Archimedean.HilbertBasisSquareSumComposition
public import RequestProject.Archimedean.FiniteChartPlaneL2Assembly
public import RequestProject.Archimedean.ComplexFibreFiniteChartSynthesis

/-! Basis-square summability on the original line Hilbert carrier for
the actual corrected counted operator transported through the genuine
coordinate, assembly, slicing and synthesis maps. No global heat identity
or orthogonality of the finite chart projection is assumed. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance correctedTransportSquarePointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

local instance correctedTransportSquareIndexMeasurable : MeasurableSpace P.frames := ⊤

local notation "E" => ComplexFibreLineL2 C σ hSmooth L P A H
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "τ" => complexFibreFrozenResidualResolventTime C σ hSmooth L P A H
local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "V" => finiteChartPlaneL2ToArray P.frames
local notation "Coords" => complexFibreLineL2FiniteCoordinates C σ hSmooth L P A H
local notation "Synth" => complexFibreFiniteChartSynthesis C σ hSmooth L P A H

theorem complexFibreFrozenCorrected_bounded_transport_square_sum
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ)
    {ι : Type*} (e : HilbertBasis ι ℂ E) :
    Summable (fun i => ‖Synth (V
      ((complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H t ht htτ).operator
        (U (Coords (e i)))))‖^2) ∧
      (∑' i, ‖Synth (V
        ((complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H t ht htτ).operator
          (U (Coords (e i)))))‖^2) ≤
        (‖(Synth).comp V‖^2 * ‖(U).comp Coords‖^2) *
          complexFibreFrozenCorrectedCountedSquareBound C σ hSmooth L P A H t := by
  obtain ⟨s,hs,⟨b⟩⟩ := exists_finiteChartPlane_countable_hilbertBasis P.frames
  letI : Countable s := hs
  obtain ⟨hS,hSbound⟩ := complexFibreFrozenCorrectedCountedSchur_basis_square_sum
    C σ hSmooth L P A H t ht htτ b
  have h := complexHilbertBasis_comp_bounded_square_sum e b b
    ((Synth).comp V)
    (complexFibreFrozenCorrectedCountedSchur C σ hSmooth L P A H t ht htτ).operator
    ((U).comp Coords) hS.summable
  refine ⟨h.1,?_⟩
  exact h.2.trans (mul_le_mul_of_nonneg_left hSbound
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

end ArithCoh.Archimedean
