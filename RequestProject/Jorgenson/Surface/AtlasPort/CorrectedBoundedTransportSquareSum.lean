module

public import RequestProject.Jorgenson.Surface.AtlasPort.FrozenCorrectedCountedSquareSum
public import RequestProject.Archimedean.FiniteChartPlaneCountableHilbertBasis
public import RequestProject.Archimedean.HilbertBasisSquareSumComposition
public import RequestProject.Archimedean.FiniteChartPlaneL2Assembly
public import RequestProject.Jorgenson.Surface.AtlasPort.FiniteChartSynthesis

/-! Basis-square summability on the original line Hilbert carrier for
the actual corrected counted operator transported through the genuine
coordinate, assembly, slicing and synthesis maps. No global heat identity
or orthogonality of the finite chart projection is assumed. -/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory

open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

local instance correctedTransportSquareIndexMeasurable : MeasurableSpace P.frames := ⊤

local notation "E" => ComplexFibreLineL2 𝔛 P A H
local notation "μ" => finiteChartPlaneMeasure P.frames
local notation "τ" => complexFibreFrozenResidualResolventTime 𝔛 P A H
local notation "U" => finiteChartPlaneL2FromArray P.frames
local notation "V" => finiteChartPlaneL2ToArray P.frames
local notation "Coords" => complexFibreLineL2FiniteCoordinates 𝔛 P A H
local notation "Synth" => complexFibreFiniteChartSynthesis 𝔛 P A H

theorem complexFibreFrozenCorrected_bounded_transport_square_sum
    (t : ℝ) (ht : 0 < t) (htτ : t ≤ τ)
    {ι : Type*} (e : HilbertBasis ι ℂ E) :
    Summable (fun i => ‖Synth (V
      ((complexFibreFrozenCorrectedCountedSchur 𝔛 P A H t ht htτ).operator
        (U (Coords (e i)))))‖^2) ∧
      (∑' i, ‖Synth (V
        ((complexFibreFrozenCorrectedCountedSchur 𝔛 P A H t ht htτ).operator
          (U (Coords (e i)))))‖^2) ≤
        (‖(Synth).comp V‖^2 * ‖(U).comp Coords‖^2) *
          complexFibreFrozenCorrectedCountedSquareBound 𝔛 P A H t := by
  obtain ⟨s,hs,⟨b⟩⟩ := exists_finiteChartPlane_countable_hilbertBasis P.frames
  letI : Countable s := hs
  obtain ⟨hS,hSbound⟩ := complexFibreFrozenCorrectedCountedSchur_basis_square_sum
    𝔛 P A H t ht htτ b
  have h := complexHilbertBasis_comp_bounded_square_sum e b b
    ((Synth).comp V)
    (complexFibreFrozenCorrectedCountedSchur 𝔛 P A H t ht htτ).operator
    ((U).comp Coords) hS.summable
  refine ⟨h.1,?_⟩
  exact h.2.trans (mul_le_mul_of_nonneg_left hSbound
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

end ArithCoh.Archimedean.AtlasPort