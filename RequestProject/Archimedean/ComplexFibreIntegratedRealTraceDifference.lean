module

public import RequestProject.Archimedean.ComplexFibreScalarCompletedTraceDifference
public import RequestProject.Archimedean.ComplexFibreScalarDirichletVariation

set_option autoImplicit false

/-!
# Genuine completed circle trace differences on the original unit-line graph

The scalar closed graph and the original integrated unit-line graph were
constructed independently and proved isometrically equivalent. We restrict
that *proved* scalar/unit product isometry to the actual graph submodules
and transport the already constructed real trace-difference operator.
No metric/PDE compatibility is postulated; it is inherited from the
established equality of the original closed graphs.

This supplies the exact bounded two-circle trace-difference operator on
the same Hilbert graph in which the actual Dirichlet minimizers live.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance integratedRealTraceDifferenceTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "S" => complexFibreScalarClosedGraph C σ hSmooth P A

local instance integratedRealTraceDifferenceGraphNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G
local instance integratedRealTraceDifferenceScalarNormed : NormedSpace ℂ S :=
  Submodule.normedSpace S

/-- Exact canonical unit-to-scalar graph map. Its image lies in the
independently closed scalar graph because the earlier source proved equality
of the two original closed graphs under the true coefficient isometry. -/
def complexFibreUnitGraphToScalarGraph : G →L[ℂ] S :=
  (((complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).symm.toContinuousLinearMap).comp
    G.subtypeL).codRestrict S (by
    intro g
    apply (complexFibreScalarUnitGraphAmbientEquiv_mem_iff C σ hSmooth P A
      ((complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).symm g.val)).mp
    simpa only [LinearIsometryEquiv.apply_symm_apply] using g.property)

/-- The transport is isometric because it is literally the restriction
of the previously constructed product isometry, not an invented graph norm. -/
theorem complexFibreUnitGraphToScalarGraph_norm
    (g : G) :
    ‖complexFibreUnitGraphToScalarGraph C σ hSmooth P A g‖ = ‖g‖ :=
  (complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).symm.norm_map g.val

/-- Compatibility on every original smooth scalar, identifying exactly
the two previously constructed literal smooth graph embeddings. -/
theorem complexFibreUnitGraphToScalarGraph_ofSmooth
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreUnitGraphToScalarGraph C σ hSmooth P A
      (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f) =
        complexFibreScalarSmoothGraphCore C σ hSmooth P A f := by
  apply Subtype.ext
  apply (complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).injective
  change (complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A)
      ((complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A).symm
        (complexFibreIntegratedGlobalGraphCoordinates C σ hSmooth O P A H
          ((complexFibreScalarUnitEnergyCoreEquiv C σ hSmooth P A) f))) =
    (complexFibreScalarUnitGraphAmbientEquiv C σ hSmooth P A)
      (complexFibreScalarGraphCoordinates C σ hSmooth P A f)
  rw [LinearIsometryEquiv.apply_symm_apply]
  exact (complexFibreScalarUnitGraphAmbientEquiv_ofSmooth C σ hSmooth P A f).symm

/-- The canonical two-radius real trace-difference operator on the
*original completed integrated unit-line graph* used by the genuine
Dirichlet minimizers. Real-linearity is essential here. -/
def complexFibreIntegratedRealCircleTraceDifference
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (a : ℝ) : G →L[ℝ] WentworthCircle.H :=
  (complexFibreScalarCompletedRealCircleTraceDifference
    C σ hSmooth P A j b hBj a).comp
      (complexFibreUnitGraphToScalarGraph C σ hSmooth P A).restrictScalars ℝ

/-- On the original smooth core, the transported completed operator
equals the literal difference of the two genuine geometric circle traces. -/
theorem complexFibreIntegratedRealCircleTraceDifference_ofSmooth
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreIntegratedRealCircleTraceDifference
        C σ hSmooth P A j b hBj a
        (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f) =
      complexFibreSmoothScalarRealCircleTraceDifference
        C σ hSmooth j b hBj a f := by
  change complexFibreScalarCompletedRealCircleTraceDifference
    C σ hSmooth P A j b hBj a
    (complexFibreUnitGraphToScalarGraph C σ hSmooth P A
      (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)) = _
  rw [complexFibreUnitGraphToScalarGraph_ofSmooth]
  exact complexFibreScalarCompletedRealCircleTraceDifference_ofSmooth
    C σ hSmooth P A j a b hab hBj f

/-- The uniform O(sqrt(b-a)) trace-difference estimate applies to every
point of the actual completed graph with no supplied boundary trace. -/
theorem complexFibreIntegratedRealCircleTraceDifference_norm_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G) :
    ‖complexFibreIntegratedRealCircleTraceDifference
        C σ hSmooth P A j b hBj a g‖ ≤
      complexFibreRealCircleTraceDifferenceConstant a b * ‖g‖ := by
  have h := complexFibreScalarCompletedRealCircleTraceDifference_norm_le
    C σ hSmooth P A j a b hab hBj
    (complexFibreUnitGraphToScalarGraph C σ hSmooth P A g)
  simpa only [complexFibreIntegratedRealCircleTraceDifference,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.restrictScalars_apply,
    complexFibreUnitGraphToScalarGraph_norm] using h

/-- Strong continuity of two-radius geometric trace differences for every
actual completed Dirichlet graph input as the inner circle approaches the
fixed outer circle. This does not assume a single-circle trace exists. -/
theorem complexFibreIntegratedRealCircleTraceDifference_tendsto_zero
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G) :
    Tendsto (fun a : ℝ =>
      complexFibreIntegratedRealCircleTraceDifference
        C σ hSmooth P A j b hBj a g) (𝓝[<] b) (𝓝 0) :=
  complexFibreScalarCompletedRealCircleTraceDifference_tendsto_zero
    C σ hSmooth P A j b hBj
      (complexFibreUnitGraphToScalarGraph C σ hSmooth P A g)

end ArithCoh.Archimedean
end
