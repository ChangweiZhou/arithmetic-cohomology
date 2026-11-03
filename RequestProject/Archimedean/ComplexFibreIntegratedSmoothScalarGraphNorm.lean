module

public import RequestProject.Archimedean.ComplexFibreSmoothRestrictedRealArea
public import RequestProject.Archimedean.ComplexFibreIntegratedRealSingleTrace
public import RequestProject.Archimedean.ComplexFibreScalarSmoothGraphCore

set_option autoImplicit false

/-!
# Density and energy identity of the ORIGINAL smooth scalar core in the
# ORIGINAL unit-line integrated global Hilbert graph

The original unit-line graph already has dense smooth line-section
coordinates; the existing scalar/unit core equivalence shows those
coordinates are EXACTLY the actual original smooth scalar graph pairs.
The independently established scalar/unit graph isometry then computes
the completed derivative norm on those original scalar core elements
using the original scalar dbar energy, not an assumed PDE norm law.

These two results supply the precise Hilbert closure interface for the
inner disk-zero trace argument, without building any new graph model.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance integratedSmoothScalarNormTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance integratedSmoothScalarNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- The original smooth scalar graph pairs are dense in the actual
integrated original unit-line graph. This follows by the surjective
scalar/unit smooth equivalence and the EXISTING original line-core
density. No new density premise or completed-graph carrier is supplied. -/
theorem complexFibreScalarEnergyGraphOfSmooth_denseRange :
    DenseRange (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A) := by
  apply (complexFibreIntegratedGlobalGraphOfSmooth_denseRange
    C σ hSmooth O P A H).mono
  rintro _ ⟨s, rfl⟩
  obtain ⟨f, hf⟩ :=
    (complexFibreScalarUnitEnergyCoreEquiv C σ hSmooth P A).surjective s
  refine ⟨f, ?_⟩
  change complexFibreIntegratedGlobalGraphOfSmooth C σ hSmooth O P A H
      (complexFibreScalarUnitEnergyCoreEquiv C σ hSmooth P A f) =
    complexFibreIntegratedGlobalGraphOfSmooth C σ hSmooth O P A H s
  rw [hf]

/-- Exact graph NORM comparison on the literal original smooth scalar
core, inherited from the previously proved scalar/unit graph isometry. -/
theorem complexFibreScalarEnergyGraphOfSmooth_norm_sq
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ‖complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f‖ ^ 2 =
      ‖complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f‖ ^ 2 +
        complexFibreScalarDbarEnergy C σ hSmooth P f := by
  let g := complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f
  have hs := complexFibreUnitGraphToScalarGraph_norm C σ hSmooth P A g
  rw [complexFibreUnitGraphToScalarGraph_ofSmooth] at hs
  have ht := complexFibreScalarSmoothGraphCore_norm_sq
    C σ hSmooth P A f
  calc
    ‖g‖ ^ 2 =
        ‖complexFibreScalarSmoothGraphCore C σ hSmooth P A f‖ ^ 2 := by
      rw [← hs]
    _ = _ := ht

/-- The first completed graph coordinate at an original smooth scalar
has exactly the scalar-area L² norm, using the existing genuine
scalar/unit completion isometry. -/
theorem complexFibreScalarEnergyGraphOfSmooth_input_norm
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ‖complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H
      (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)‖ =
    ‖complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f‖ := by
  let g := complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f
  calc
    ‖complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H g‖ =
      ‖complexFibreScalarEnergyInput C σ hSmooth P A g‖ := by
        exact ((complexFibreUnitLineScalarAreaL2Equiv C σ hSmooth P A).norm_map _).symm
    _ = ‖complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f‖ := by
      rw [complexFibreScalarEnergyInput_ofSmooth]

/-- The SECOND original integrated graph coordinate carries the
original scalar dbar energy with EXACT squared norm, not a new
abstract closed differential or an unverified pointwise gradient law. -/
theorem complexFibreScalarEnergyGraphOfSmooth_derivative_norm_sq
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ‖complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
      (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)‖ ^ 2 =
        complexFibreScalarDbarEnergy C σ hSmooth P f := by
  let g := complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f
  have hgraph :=
    complexFibreScalarEnergyGraphOfSmooth_norm_sq C σ hSmooth P A f
  have hinput :=
    complexFibreScalarEnergyGraphOfSmooth_input_norm C σ hSmooth P A f
  have hsplit :=
    complexFibreIntegratedGlobalGraph_norm_sq C σ hSmooth O P A H g
  change ‖g‖ ^ 2 =
    ‖complexFibreIntegratedGlobalGraphInput C σ hSmooth O P A H g‖ ^ 2 +
    ‖complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H g‖ ^ 2
    at hsplit
  change ‖g‖ ^ 2 = _ at hgraph
  rw [hinput] at hsplit
  linarith

end ArithCoh.Archimedean
end
