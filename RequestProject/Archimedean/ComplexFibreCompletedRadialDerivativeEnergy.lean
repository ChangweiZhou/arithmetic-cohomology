module

public import RequestProject.Archimedean.ComplexFibreDirichletBoundaryRealTraceZero
public import RequestProject.Archimedean.ComplexFibreIntegratedSmoothScalarGraphNorm

set_option autoImplicit false

/-!
# Sharp radial real trace-difference bound by the COMPLETED dbar seminorm

Earlier real trace extensions retained only the full graph norm. The
original smooth radial energy estimate was stronger: the squared Haar
boundary difference was controlled by (2/pi)*(b-a) times the original
smooth scalar dbar energy.

The actual derivative norm on the dense original smooth scalar graph
was separately identified with that energy. The set of completed graph
points satisfying the resulting inequality is closed. Therefore the
sharp DERIVATIVE-SEMINORM bound holds for every completed graph point.

No Poincare inequality or non-uniform graph coercivity is inserted.
This sharp bound is exactly what combines with zero inner real trace
to establish density of actual exterior harmonic traces.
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
local instance completedRadialDerivativeTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance completedRadialDerivativeNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- The actual completed REAL two-circle trace difference contracts
the original COMPLETED scalar dbar derivative seminorm with the exact
conformal factor, without involving the scalar L² input or full
graph norm on the right. -/
theorem complexFibreIntegratedRealCircleTraceDifference_derivative_sq_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G) :
    ‖complexFibreIntegratedRealCircleTraceDifference
      C σ hSmooth P A j b hBj a g‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ((b - a) *
        (4 * ‖complexFibreIntegratedGlobalGraphDerivative
          C σ hSmooth O P A H g‖ ^ 2)) := by
  let Trace := complexFibreIntegratedRealCircleTraceDifference
    C σ hSmooth P A j b hBj a
  let Der := complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
  have hClosed : IsClosed {x : G |
      ‖Trace x‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ((b - a) * (4 * ‖Der x‖ ^ 2))} :=
    isClosed_le (by fun_prop) (by fun_prop)
  apply DenseRange.induction_on
    (complexFibreScalarEnergyGraphOfSmooth_denseRange
      C σ hSmooth P A) g hClosed
  intro f
  let gf := complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f
  have ht := complexFibreIntegratedRealCircleTraceDifference_ofSmooth
    C σ hSmooth P A j a b hab hBj f
  have hd := complexFibreScalarEnergyGraphOfSmooth_derivative_norm_sq
    C σ hSmooth P A f
  have hs := complexFibreSmoothScalar_realPart_circleTrace_difference_energy_le
    C σ hSmooth P A f j a b hab hBj
  change ‖complexFibreSmoothScalarRealCircleTraceDifference
    C σ hSmooth j b hBj a f‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ((b - a) *
        (4 * complexFibreScalarDbarEnergy C σ hSmooth P f)) at hs
  change ‖Trace gf‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ((b - a) * (4 * ‖Der gf‖ ^ 2))
  rw [ht, hd]
  exact hs

/-- The same sharp estimate for the difference of the two INDEPENDENTLY
constructed completed single-circle real traces. It is not an axiom
postulating that the trace difference equals a radial energy operator. -/
theorem complexFibreIntegratedRealCircleTrace_sub_derivative_sq_le
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (g : G) :
    ‖complexFibreIntegratedRealCircleTraceAt
       C σ hSmooth P A j b hBj g -
      complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j a
          ((Metric.closedBall_subset_closedBall
            (Real.exp_le_exp.mpr hab.le)).trans hBj) g‖ ^ 2 ≤
      (2 * Real.pi)⁻¹ * ((b - a) *
        (4 * ‖complexFibreIntegratedGlobalGraphDerivative
          C σ hSmooth O P A H g‖ ^ 2)) := by
  rw [complexFibreIntegratedRealCircleTrace_sub_eq_difference
    C σ hSmooth P A j a b hab hBj g]
  exact complexFibreIntegratedRealCircleTraceDifference_derivative_sq_le
    C σ hSmooth P A j a b hab hBj g

end ArithCoh.Archimedean
end
