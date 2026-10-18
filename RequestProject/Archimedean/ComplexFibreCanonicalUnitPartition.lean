module

public import RequestProject.Archimedean.ComplexFibreCanonicalUnitMetric
public import RequestProject.Archimedean.ComplexFibreFiniteFramePartition

/-! The actual structure sheaf is locally free of rank one. Hence the
existing compactness/partition construction supplies a partition on its
actual frame atlas without a supplied rank-one or partition premise. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

/-- The canonical structure-module unit has an actual local rank-one frame. -/
theorem complexFibreUnitLine_locallyRankOne :
    LocallyRankOne (SheafOfModules.unit C.X.ringCatSheaf) := by
  intro x
  refine ⟨⊤, by trivial, ⟨?_⟩⟩
  exact (Scheme.Modules.restrictFunctorIsoPullback (⊤ : C.X.Opens).ι).app _ ≪≫
    pullbackUnitIso (⊤ : C.X.Opens).ι

/-- A partition constructed on the original unit-line atlas. Its choice
will disappear from the intrinsic pairing and Bergman density theorems. -/
def complexFibreCanonicalUnitPartition :
    ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf) :=
  complexFibreFiniteFramePartition C σ hSmooth _
    (complexFibreUnitLine_locallyRankOne C)

end ArithCoh.Archimedean
