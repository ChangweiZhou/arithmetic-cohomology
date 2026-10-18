module

public import RequestProject.Archimedean.ComplexFibreSmoothRealAnnularTraceAnchor
public import RequestProject.Archimedean.ComplexFibreIntegratedSmoothScalarGraphNorm

set_option autoImplicit false

/-!
# The genuine completed graph's REAL circle trace is local to an annulus

The original smooth circle trace is controlled by the L² mass restricted
to the genuine OPEN annulus surrounding its inner side, plus an energy
error that shrinks with the averaging interval. The original smooth
scalar graph is dense and the original annulus restriction is bounded.
Thus the SAME inequality extends as a closed property to EVERY actual
completed graph element; no boundary trace or locality is assumed.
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
local instance annularCompletedTraceTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance annularCompletedTraceMeasurable :
    MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance annularCompletedTraceBorel :
    BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local notation "μ" => complexFibreGlobalAreaMeasure C σ hSmooth O P A
local instance completedAnnularTraceNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- Bounded ORIGINAL scalar area-L² restriction to the literal open
annulus in the original complex fibre. It acts on the actual
Dirichlet minimizer graph input; its definition does NOT mention
a trace or an exterior continuation operator. -/
def complexFibreScalarOpenAnnulusRestriction
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) :
    G →L[ℂ] Lp ℂ 2 (μ.restrict
      (complexFibreOriginalOpenAnnulus C σ hSmooth j a b)) :=
  (LpToLpRestrictCLM (ComplexRationalPoint C σ) ℂ ℂ μ 2
    (complexFibreOriginalOpenAnnulus C σ hSmooth j a b)).comp
      (complexFibreScalarEnergyInput C σ hSmooth P A)

/-- This restricted original completed input is exactly the restriction
of the actual scalar smooth representative on every original core. -/
theorem complexFibreScalarOpenAnnulusRestriction_ofSmooth
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    complexFibreScalarOpenAnnulusRestriction C σ hSmooth P A j a b
      (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f) =
    LpToLpRestrictCLM (ComplexRationalPoint C σ) ℂ ℂ μ 2
      (complexFibreOriginalOpenAnnulus C σ hSmooth j a b)
      (complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f) := by
  change LpToLpRestrictCLM (ComplexRationalPoint C σ) ℂ ℂ μ 2
    (complexFibreOriginalOpenAnnulus C σ hSmooth j a b)
      (complexFibreScalarEnergyInput C σ hSmooth P A
        (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)) = _
  rw [complexFibreScalarEnergyInput_ofSmooth]

/-- Completed annular real trace anchor, with one geometry-dependent
m>0 valid for all smooth and nonsmooth completed graph elements.
The mass term is supported on the literal open annulus (a,b). -/
theorem exists_complexFibreCompletedAnnularRealTraceAnchor
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ∃ m : ℝ, 0 < m ∧
      ∀ (s c : ℝ), a < s → s < c → c < b →
      ∀ g : G,
        m * (Real.exp (2 * s) * (c - s)) *
          ‖complexFibreIntegratedRealCircleTraceAt
            C σ hSmooth P A j b hBj g‖ ^ 2 ≤
        2 * (2 * Real.pi)⁻¹ *
          ‖complexFibreScalarOpenAnnulusRestriction
            C σ hSmooth P A j a b g‖ ^ 2 +
        m * (Real.exp (2 * s) * (c - s)) *
          (8 * (2 * Real.pi)⁻¹ * (b - s) *
            ‖complexFibreIntegratedGlobalGraphDerivative
              C σ hSmooth O P A H g‖ ^ 2) := by
  obtain ⟨m, hm, hSmooth⟩ :=
    exists_complexFibreSmoothRealAnnularTraceAnchor
      C σ hSmooth P A j a b hab hBj
  refine ⟨m, hm, ?_⟩
  intro s c has hsc hcb g
  let T := complexFibreIntegratedRealCircleTraceAt C σ hSmooth P A j b hBj
  let R := complexFibreScalarOpenAnnulusRestriction C σ hSmooth P A j a b
  let D := complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
  let k : ℝ := Real.exp (2 * s) * (c - s)
  let α : ℝ := 2 * (2 * Real.pi)⁻¹
  let β : ℝ := 8 * (2 * Real.pi)⁻¹ * (b - s)
  have hClosed : IsClosed {x : G |
      m * k * ‖T x‖ ^ 2 ≤ α * ‖R x‖ ^ 2 +
        m * k * (β * ‖D x‖ ^ 2)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hCore (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
      m * k *
        ‖T (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)‖ ^ 2 ≤
      α * ‖R (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)‖ ^ 2 +
        m * k * (β * ‖D (complexFibreScalarEnergyGraphOfSmooth
          C σ hSmooth P A f)‖ ^ 2) := by
    have h := hSmooth s c has hsc hcb f
    simpa only [T, R, D, k, α, β,
      complexFibreIntegratedRealCircleTraceAt_ofSmooth,
      complexFibreScalarOpenAnnulusRestriction_ofSmooth,
      complexFibreScalarEnergyGraphOfSmooth_derivative_norm_sq] using h
  have h := DenseRange.induction_on
    (complexFibreScalarEnergyGraphOfSmooth_denseRange C σ hSmooth P A)
    g hClosed hCore
  change m * (Real.exp (2 * s) * (c - s)) *
    ‖complexFibreIntegratedRealCircleTraceAt C σ hSmooth P A j b hBj g‖ ^ 2 ≤
      2 * (2 * Real.pi)⁻¹ *
        ‖complexFibreScalarOpenAnnulusRestriction C σ hSmooth P A j a b g‖ ^ 2 +
      m * (Real.exp (2 * s) * (c - s)) *
        (8 * (2 * Real.pi)⁻¹ * (b - s) *
          ‖complexFibreIntegratedGlobalGraphDerivative
            C σ hSmooth O P A H g‖ ^ 2)
  exact h

end ArithCoh.Archimedean
end
