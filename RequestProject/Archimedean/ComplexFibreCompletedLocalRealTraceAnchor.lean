module

public import RequestProject.Archimedean.ComplexFibreIntegratedSmoothScalarGraphNorm
public import RequestProject.Archimedean.ComplexFibreSmoothLocalRealTraceAnchor

set_option autoImplicit false

/-!
# The LOCAL radial trace inequality on the genuine completed Dirichlet graph

The dense original smooth scalar graph, the true local mass comparison
with the original open-disk restriction, and the original differential
norm give a closed-property extension of the local trace inequality.

A single strictly positive geometric constant m works for ALL completed
graph elements and ALL interior averaging radii s<c<t. This is essential:
a datum- or radius-dependent m would not suffice to force the trace
of a disk-vanishing element to vanish.

No boundary measure-zero lemma, abstract trace operator, or formal
L² norm law is supplied; this uses only the already constructed
original scalar area measure, literal smooth traces, and their
bounded graph extension.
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
local instance completedLocalTraceTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance completedLocalTraceMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance completedLocalTraceBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance completedLocalTraceGraphNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- The original local area mass estimate now holds on the literal
completed graph, not just on smooth data. The prescribed Dirichlet
disk is OPEN, of logarithmic radius R; the trace circle at radius t
is strictly inside it. The original coordinate closed disk for t
is contained in the original chart. The same m works for every
averaging interval and every completed input. -/
theorem exists_complexFibreCompletedLocalRealTraceAnchor
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (t R : ℝ) (htR : t < R)
    (hTj : Metric.closedBall (0 : ℂ) (Real.exp t) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ∃ m : ℝ, 0 < m ∧
      ∀ (s c : ℝ), s < c → c < t →
      ∀ g : G,
        m * (Real.exp (2 * s) * (c - s)) *
          ‖complexFibreIntegratedRealCircleTraceAt
            C σ hSmooth P A j t hTj g‖ ^ 2 ≤
        2 * (2 * Real.pi)⁻¹ *
          ‖complexFibreScalarDiskRestriction C σ hSmooth P A j R g‖ ^ 2 +
        m * (Real.exp (2 * s) * (c - s)) *
          (8 * (2 * Real.pi)⁻¹ * (t - s) *
            ‖complexFibreIntegratedGlobalGraphDerivative
              C σ hSmooth O P A H g‖ ^ 2) := by
  obtain ⟨m, hm, hSmoothAnchor⟩ :=
    exists_complexFibreSmoothLocalRealTraceAnchor
      C σ hSmooth P A j t hTj
  refine ⟨m, hm, ?_⟩
  intro s c hsc hct g
  let k : ℝ := Real.exp (2 * s) * (c - s)
  let α : ℝ := 2 * (2 * Real.pi)⁻¹
  let β : ℝ := 8 * (2 * Real.pi)⁻¹ * (t - s)
  let Trace := complexFibreIntegratedRealCircleTraceAt C σ hSmooth P A j t hTj
  let Restr := complexFibreScalarDiskRestriction C σ hSmooth P A j R
  let Der := complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
  have hα : 0 ≤ α := by dsimp [α]; positivity
  have hClosed :
      IsClosed {z : G |
        m * k * ‖Trace z‖ ^ 2 ≤
          α * ‖Restr z‖ ^ 2 +
            m * k * (β * ‖Der z‖ ^ 2)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  apply DenseRange.induction_on
    (complexFibreScalarEnergyGraphOfSmooth_denseRange
      C σ hSmooth P A) g hClosed
  intro f
  let gf := complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f
  have hLocal := hSmoothAnchor s c hsc hct f
  have hArea :=
    complexFibreSmoothScalar_innerRealSq_le_diskRestriction_norm_sq
      C σ hSmooth P A f j t R htR
  have hDer :=
    complexFibreScalarEnergyGraphOfSmooth_derivative_norm_sq
      C σ hSmooth P A f
  have hAt :=
    complexFibreIntegratedRealCircleTraceAt_ofSmooth
      C σ hSmooth P A j t hTj f
  have hSmall :
      α * (∫ p in
        (complexFibreLineFrameChart C σ hSmooth O j).symm ''
          Metric.closedBall (0 : ℂ) (Real.exp t),
        (f.val p).re ^ 2
          ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) ≤
        α * ‖Restr gf‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hArea hα
  change m * k * ‖Trace gf‖ ^ 2 ≤
    α * ‖Restr gf‖ ^ 2 + m * k * (β * ‖Der gf‖ ^ 2)
  rw [hAt]
  have hLocal' :
      m * k *
        ‖complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j t hTj f‖ ^ 2 ≤
      α * (∫ p in
        (complexFibreLineFrameChart C σ hSmooth O j).symm ''
          Metric.closedBall (0 : ℂ) (Real.exp t),
        (f.val p).re ^ 2
          ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) +
        m * k * (β *
          complexFibreScalarDbarEnergy C σ hSmooth P f) := by
    simpa only [k, α, β, mul_assoc] using hLocal
  calc
    _ ≤ α * (∫ p in
        (complexFibreLineFrameChart C σ hSmooth O j).symm ''
          Metric.closedBall (0 : ℂ) (Real.exp t),
        (f.val p).re ^ 2
          ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) +
          m * k * (β *
            complexFibreScalarDbarEnergy C σ hSmooth P f) := hLocal'
    _ ≤ α * ‖Restr gf‖ ^ 2 +
          m * k * (β *
            complexFibreScalarDbarEnergy C σ hSmooth P f) :=
      add_le_add_right hSmall _
    _ = α * ‖Restr gf‖ ^ 2 +
          m * k * (β * ‖Der gf‖ ^ 2) := by
      rw [hDer]

end ArithCoh.Archimedean
end
