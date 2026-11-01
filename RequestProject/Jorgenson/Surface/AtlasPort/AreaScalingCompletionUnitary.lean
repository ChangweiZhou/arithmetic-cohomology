module

public import RequestProject.Jorgenson.Surface.AtlasPort.AreaScalingSmoothUnitary
public import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Genuine completed degree-zero Hilbert unitary under constant area scaling

The project defines its literal coefficient Hilbert space as the Completion
of the smooth energy space, with a dense isometric embedding `toComplₗᵢ`.
The smooth area-scaling producer constructs a normalized isometric linear
equivalence from the ORIGINAL metric A to the actually rescaled metric cA.
Mathlib's `LinearEquiv.extendOfIsometry` extends that genuine equivalence,
via the two already proved dense embeddings, to the literal completed
degree-zero Hilbert spaces.

This removes the previously missing completed UNITARY prerequisite in M2.
It does not yet transport the graph/domain of the original closed dbar or
prove `lambda_(cA)=lambda_A/c`; those are the next *operator* steps.
No eigenvalue relation, Quillen anomaly, GAGA, or Mumford isomorphism
is supplied as a hypothesis in this construction.

DRAFT: requires pinned Lean build and standard-only axiom receipt.
-/

@[expose] public noncomputable section
set_option autoImplicit false

open CategoryTheory TopologicalSpace

open scoped InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort
variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)
  (c : ℝ) (hc : 0 < c)

local notation "A1" => complexFibreSmoothAreaDensityScale 𝔛 A c hc
local notation "E0" => ComplexFibreLineEnergySection 𝔛 P A H
local notation "E1" => ComplexFibreLineEnergySection 𝔛 P A1 H
local notation "U0" => complexFibreLineEnergySectionAreaScaleUnitary
  𝔛 P A H c hc
local notation "j0" => complexFibreLineL2Embedding 𝔛 P A H
local notation "j1" => complexFibreLineL2Embedding 𝔛 P A1 H

/-- A real geometric norm identity on the two *actual* dense smooth
embeddings, not a supplied norm-equivalence axiom. -/
theorem complexFibreAreaScaledEmbeddings_norm (f : E0) :
    ‖j1 (U0 f)‖ = ‖j0 f‖ := by
  calc
    ‖j1 (U0 f)‖ = ‖U0 f‖ := (j1).norm_map _
    _ = ‖f‖ := (U0).norm_map f
    _ = ‖j0 f‖ := ((j0).norm_map f).symm

/-- The completed Hilbert-space unitary between the ORIGINAL
degree-zero complex-fibre L² completions for A and cA.
The input norm comparison and density are both proved upstream. -/
def complexFibreLineL2AreaScaleUnitary :
    ComplexFibreLineL2 𝔛 P A H ≃ₗᵢ[ℂ]
      ComplexFibreLineL2 𝔛 P A1 H :=
  (U0).toLinearEquiv.extendOfIsometry
    (j0).toLinearMap (j1).toLinearMap
    (complexFibreLineL2Embedding_denseRange 𝔛 P A H)
    (complexFibreLineL2Embedding_denseRange 𝔛 P A1 H)
    (complexFibreAreaScaledEmbeddings_norm 𝔛 P A H c hc)

/-- It extends the same concrete normalized smooth map: no new
arbitrary equivalence is substituted for the actual completion. -/
theorem complexFibreLineL2AreaScaleUnitary_onSmooth (f : E0) :
    complexFibreLineL2AreaScaleUnitary 𝔛 P A H c hc
      (j0 f) = j1 (U0 f) := by
  exact LinearEquiv.extendOfIsometry_eq (U0).toLinearEquiv
    (j0).toLinearMap (j1).toLinearMap _ _ _ f

end ArithCoh.Archimedean.AtlasPort