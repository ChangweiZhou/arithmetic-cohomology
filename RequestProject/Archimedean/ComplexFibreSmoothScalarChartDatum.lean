module

public import RequestProject.Archimedean.ComplexFibreGlobalChartTests
public import RequestProject.Archimedean.ComplexFibreCanonicalScalarPairing
public import RequestProject.Archimedean.ChartCompactTargetCutoff
public import RequestProject.Archimedean.ChartSupportedCoefficientTest

set_option autoImplicit false

/-!
# Produce ORIGINAL globally smooth scalar data with prescribed chart values

For every truly smooth complex plane function u and each compact original
coordinate disk B inside the chosen genuine frame-chart target, construct
a compactly supported coefficient test χ(z) c_j(z) u(z), where c_j is
the REAL original nonvanishing holomorphic canonical unit coefficient.
Use the previously constructed global chart-test lift and the proved
scalar/unit equivalence. On B, the original canonical unit cancels,
and the resulting global scalar is literally u in the chosen chart.

Neither a chart extension premise nor a circle trace existence theorem
is supplied. In particular this construction allows independent
prescription of the smooth Fourier boundary tests needed for REAL
boundary trace density.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarChartDatumTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The original supported coefficient test for arbitrary smooth data
u:ℂ→ℂ. The canonical unit coefficient, original geometric cutoff
and chart are the previously constructed ones. -/
def complexFibreSmoothScalarChartDatumTest
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (u : ℂ → ℂ) (hu : ContDiff ℝ ∞ u) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth O j, ℂ) :=
  let B := Metric.closedBall (0 : ℂ) (Real.exp b)
  let ψ := chartCompactTargetCutoff
      (complexFibreLineFrameTarget C σ hSmooth O j)
      B (isCompact_closedBall _ _) hBj
  chartSupportedCoefficientTest ψ ψ.contDiff ψ.hasCompactSupport ψ.tsupport_subset
    (fun z => complexFibreCanonicalUnitCoefficient C σ hSmooth j z * u z)
    ((((complexFibreCanonicalUnitCoefficient_analyticOnNhd
      C σ hSmooth j).contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ).mul
      hu.contDiffOn)

/-- The previous ORIGINAL global chart-test construction converts
the compact coefficient into a smooth scalar on the entire geometric
complex fibre, without imposing any global holomorphicity on u. -/
def complexFibreSmoothScalarChartDatum
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (u : ℂ → ℂ) (hu : ContDiff ℝ ∞ u) :
    complexFibreSmoothScalarSubmodule C σ hSmooth :=
  (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm
    (complexFibreGlobalChartTest C σ hSmooth O j
      (complexFibreSmoothScalarChartDatumTest
        C σ hSmooth j b hBj u hu))

/-- Every prescribed ORIGINAL smooth coordinate value is exactly
realized by the genuine global smooth scalar on the selected disk.
No boundary Fourier representation or Sobolev trace is assumed. -/
theorem complexFibreSmoothScalarChartDatum_apply
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (u : ℂ → ℂ) (hu : ContDiff ℝ ∞ u)
    (z : ℂ) (hz : z ∈ Metric.closedBall (0 : ℂ) (Real.exp b)) :
    (complexFibreSmoothScalarChartDatum
      C σ hSmooth j b hBj u hu).val
      ((complexFibreLineFrameChart C σ hSmooth O j).symm z) = u z := by
  classical
  let f := complexFibreSmoothScalarChartDatum
    C σ hSmooth j b hBj u hu
  let τ := complexFibreSmoothScalarChartDatumTest
    C σ hSmooth j b hBj u hu
  have hzt : z ∈ (complexFibreLineFrameChart C σ hSmooth O j).target :=
    hBj hz
  have hcore :
      complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f =
        complexFibreGlobalChartTest C σ hSmooth O j τ := by
    dsimp only [f, complexFibreSmoothScalarChartDatum]
    rw [LinearEquiv.apply_symm_apply]
  have htest :
      τ z = complexFibreCanonicalUnitCoefficient C σ hSmooth j z * u z := by
    change chartCompactTargetCutoff
      (complexFibreLineFrameTarget C σ hSmooth O j)
      (Metric.closedBall (0 : ℂ) (Real.exp b))
      (isCompact_closedBall _ _) hBj z •
        (complexFibreCanonicalUnitCoefficient C σ hSmooth j z * u z) = _
    rw [chartCompactTargetCutoff_eq_one _ _ (isCompact_closedBall _ _) hBj hz,
      one_smul]
  have hsec :
      (complexFibreGlobalChartTest C σ hSmooth O j τ).val
        j ⟨z, hzt, mem_univ _⟩ =
        complexFibreCanonicalUnitCoefficient C σ hSmooth j z * u z := by
    rw [complexFibreGlobalChartTest_apply_self]
    · exact htest
    · exact hzt
  have hcoeff :
      complexFibreCanonicalUnitCoefficient C σ hSmooth j z *
        f.val ((complexFibreLineFrameChart C σ hSmooth O j).symm z) =
      complexFibreCanonicalUnitCoefficient C σ hSmooth j z * u z := by
    have hs :=
      complexFibreScalarOpenUnitCore_coefficient
        C σ hSmooth f j z hzt
    rw [hcore] at hs
    rw [complexFibreOriginalLineCoefficient, dif_pos hzt] at hs
    change (complexFibreGlobalChartTest C σ hSmooth O j τ).val
      j ⟨z, hzt, mem_univ _⟩ =
      complexFibreCanonicalUnitCoefficient C σ hSmooth j z *
        f.val ((complexFibreLineFrameChart C σ hSmooth O j).symm z) at hs
    rw [hsec] at hs
    exact hs.symm
  exact mul_left_cancel₀
    (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth j z hzt) hcoeff

end ArithCoh.Archimedean
end
