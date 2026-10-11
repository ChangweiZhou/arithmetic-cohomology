module

public import RequestProject.Archimedean.ComplexFibreIntegratedSmoothScalarGraphNorm
public import RequestProject.Archimedean.ComplexFibreSmoothLocalRealTraceAnchor

set_option autoImplicit false

/-!
# The actual local trace inequality on the COMPLETED original unit-line graph

The previous geometric radial-average inequality had a disk-restricted
area mass on the right, but only for original smooth inputs. The exact
norm comparison for the original LpToLpRestrictCLM on the open Dirichlet
disk, together with the original scalar graph's dense smooth core,
extends it by a closed inequality to EVERY original integrated graph
element. All operators below were independently constructed earlier.

The target circle lies strictly inside the prescribed open Dirichlet
disk; we do not identify a closed disk and an open disk at their boundary.
The constant m depends only on original geometry, never on g.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance completedLocalTraceTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth O)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth O)
local notation "H" => complexFibreCanonicalUnitMetric C σ hSmooth
local notation "G" => complexFibreIntegratedGlobalGraph C σ hSmooth O P A H
local instance completedLocalTraceNormed : NormedSpace ℂ G :=
  Submodule.normedSpace G

/-- A UNIFORM, locally anchored inequality for the actual original
completed Hilbert graph. The real trace at logarithmic radius b is
bounded by (i) the L² input restricted to the actual larger OPEN
disk of logarithmic radius a and (ii) the exact original completed
dbar derivative norm. No boundary-null or input-trace compatibility
assumption enters. -/
theorem exists_complexFibreIntegratedLocalRealTraceAnchor
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b a : ℝ) (hba : b < a)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ∃ m : ℝ, 0 < m ∧ ∀ (s t : ℝ), s < t → t < b →
      ∀ g : G,
        m * (Real.exp (2 * s) * (t - s)) *
          ‖complexFibreIntegratedRealCircleTraceAt
            C σ hSmooth P A j b hBj g‖ ^ 2 ≤
        2 * (2 * Real.pi)⁻¹ *
          ‖complexFibreScalarDiskRestriction C σ hSmooth P A j a g‖ ^ 2 +
        m * (Real.exp (2 * s) * (t - s)) *
          (8 * (2 * Real.pi)⁻¹ * (b - s) *
            ‖complexFibreIntegratedGlobalGraphDerivative
              C σ hSmooth O P A H g‖ ^ 2) := by
  obtain ⟨m, hm, hSmoothAnchor⟩ :=
    exists_complexFibreSmoothLocalRealTraceAnchor
      C σ hSmooth P A j b hBj
  refine ⟨m, hm, ?_⟩
  intro s t hst htb g
  let T := complexFibreIntegratedRealCircleTraceAt
    C σ hSmooth P A j b hBj
  let R := complexFibreScalarDiskRestriction C σ hSmooth P A j a
  let D := complexFibreIntegratedGlobalGraphDerivative C σ hSmooth O P A H
  let k : ℝ := Real.exp (2 * s) * (t - s)
  let α : ℝ := 2 * (2 * Real.pi)⁻¹
  let β : ℝ := 8 * (2 * Real.pi)⁻¹ * (b - s)
  have hAlpha : 0 ≤ α := by dsimp [α]; positivity
  have hClosed : IsClosed {x : G |
      m * k * ‖T x‖ ^ 2 ≤
        α * ‖R x‖ ^ 2 + m * k * (β * ‖D x‖ ^ 2)} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hCore (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
      m * k *
          ‖T (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)‖ ^ 2 ≤
        α * ‖R (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)‖ ^ 2 +
          m * k *
            (β * ‖D (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)‖ ^ 2) := by
    have hAnchor := hSmoothAnchor s t hst htb f
    have hMass := complexFibreSmoothScalar_innerRealSq_le_diskRestriction_norm_sq
      C σ hSmooth P A f j b a hba
    have hScale :=
      mul_le_mul_of_nonneg_left hMass hAlpha
    have hCompare := add_le_add_right hScale
      (m * k * (β * complexFibreScalarDbarEnergy C σ hSmooth P f))
    have hSmoothBound :
        m * k * ‖complexFibreSmoothScalarRealCircleTraceAt
          C σ hSmooth j b hBj f‖ ^ 2 ≤
        α * ‖R (complexFibreScalarEnergyGraphOfSmooth C σ hSmooth P A f)‖ ^ 2 +
          m * k * (β * complexFibreScalarDbarEnergy C σ hSmooth P f) := by
      calc
        _ ≤ α *
            (∫ p in
              (complexFibreLineFrameChart C σ hSmooth O j).symm ''
                Metric.closedBall (0 : ℂ) (Real.exp b),
              (f.val p).re ^ 2
                ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) +
            m * k * (β * complexFibreScalarDbarEnergy C σ hSmooth P f) := by
              convert hAnchor using 1 <;> dsimp [k, α, β] <;> ring
        _ ≤ _ := hCompare
    simpa only [T, R, D,
      complexFibreIntegratedRealCircleTraceAt_ofSmooth,
      complexFibreScalarEnergyGraphOfSmooth_derivative_norm_sq] using hSmoothBound
  have h := DenseRange.induction_on
    (complexFibreScalarEnergyGraphOfSmooth_denseRange C σ hSmooth P A)
    g hClosed hCore
  change m * (Real.exp (2 * s) * (t - s)) *
      ‖complexFibreIntegratedRealCircleTraceAt
        C σ hSmooth P A j b hBj g‖ ^ 2 ≤
      2 * (2 * Real.pi)⁻¹ *
        ‖complexFibreScalarDiskRestriction C σ hSmooth P A j a g‖ ^ 2 +
      m * (Real.exp (2 * s) * (t - s)) *
        (8 * (2 * Real.pi)⁻¹ * (b - s) *
          ‖complexFibreIntegratedGlobalGraphDerivative
            C σ hSmooth O P A H g‖ ^ 2)
  exact h

end ArithCoh.Archimedean
end
