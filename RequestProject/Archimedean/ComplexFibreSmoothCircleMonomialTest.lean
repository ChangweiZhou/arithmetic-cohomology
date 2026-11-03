module

public import RequestProject.Archimedean.ComplexFibreGlobalChartTests
public import RequestProject.Archimedean.ComplexFibreSmoothScalarCircleTraceEnergyBound
public import RequestProject.Archimedean.ComplexFibreSmoothCircleTraceCutoffIndependence
public import RequestProject.Archimedean.ChartCompactTargetCutoff
public import RequestProject.Archimedean.ChartSupportedCoefficientTest

set_option autoImplicit false

/-!
# Original smooth scalar realizing the positive Fourier monomials on a circle

At a fixed original coordinate disk, take the ALREADY CONSTRUCTED
genuine compact-target cutoff ψ=1 near that closed disk. Multiply
ψ by the ORIGINAL canonical-unit coefficient u_j(z) and the normalized
monomial (z/exp b)^n. The original global chart-test lift produces a
smooth GLOBAL section of O; the independently constructed canonical
unit scalar equivalence then recovers an actual globally smooth scalar
f_n on the complex fibre.

Its literal values on the original closed coordinate disk are exactly
(z/exp b)^n. The canonical-unit coefficient cancels by its established
geometric nonvanishing; no boundary test extension operator is assumed.

This supplies concrete positive Fourier modes and, after real and
imaginary projections, both real trigonometric families.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped ContDiff Topology Distributions

namespace ArithCoh.Archimedean

open WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance originalCircleMonomialTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Actual original compact-chart test for normalized complex
coordinate monomial z^n. The full canonical unit coefficient is
retained, so the resulting smooth scalar after inverse unit
equivalence is EXACTLY the target monomial on the closed disk. -/
noncomputable def complexFibreOriginalCircleMonomialChartTest
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (n : ℕ) :
    𝓓(complexFibreLineFrameTarget C σ hSmooth O j, ℂ) := by
  let Ω := complexFibreLineFrameTarget C σ hSmooth O j
  let B := Metric.closedBall (0 : ℂ) (Real.exp b)
  let ψ := chartCompactTargetCutoff Ω B (isCompact_closedBall _ _) hBj
  have hu : ContDiffOn ℝ ∞
      (complexFibreCanonicalUnitCoefficient C σ hSmooth j) Ω :=
    ((complexFibreCanonicalUnitCoefficient_analyticOnNhd
      C σ hSmooth j).contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ
  have hp : ContDiff ℝ ∞ (fun z : ℂ => (z / (Real.exp b : ℂ)) ^ n) := by
    fun_prop
  exact chartSupportedCoefficientTest ψ ψ.contDiff
    ψ.hasCompactSupport ψ.tsupport_subset
    (fun z => complexFibreCanonicalUnitCoefficient C σ hSmooth j z *
      (z / (Real.exp b : ℂ)) ^ n)
    (hu.mul hp.contDiffOn)

/-- The test above defines an ORIGINAL globally smooth scalar on
the genuine compact complex fibre, by the independently established
complex-linear canonical-unit equivalence, not by gluing assumed data. -/
noncomputable def complexFibreOriginalCircleMonomialScalar
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (n : ℕ) :
    complexFibreSmoothScalarSubmodule C σ hSmooth :=
  (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).symm
    (complexFibreGlobalChartTest C σ hSmooth O j
      (complexFibreOriginalCircleMonomialChartTest C σ hSmooth j b hBj n))

/-- On the entire ORIGINAL geometric closed disk (not just its boundary)
the original smooth scalar constructed from the unit-weighted compact
chart test agrees literally with (z/exp b)^n. -/
theorem complexFibreOriginalCircleMonomialScalar_closedDisk
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (n : ℕ) (z : ℂ)
    (hz : z ∈ Metric.closedBall (0 : ℂ) (Real.exp b)) :
    (complexFibreOriginalCircleMonomialScalar C σ hSmooth
      j b hBj n).val
        ((complexFibreLineFrameChart C σ hSmooth O j).symm z) =
      (z / (Real.exp b : ℂ)) ^ n := by
  let Ω := complexFibreLineFrameTarget C σ hSmooth O j
  let B := Metric.closedBall (0 : ℂ) (Real.exp b)
  let t := complexFibreOriginalCircleMonomialChartTest
    C σ hSmooth j b hBj n
  let f := complexFibreOriginalCircleMonomialScalar
    C σ hSmooth j b hBj n
  have hzt : z ∈ (complexFibreLineFrameChart C σ hSmooth O j).target :=
    hBj hz
  have hunit : complexFibreCanonicalUnitCoefficient
      C σ hSmooth j z ≠ 0 :=
    complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth j z hzt
  have hCut :
      t z =
        complexFibreCanonicalUnitCoefficient C σ hSmooth j z *
          (z / (Real.exp b : ℂ)) ^ n := by
    change (chartCompactTargetCutoff Ω B
      (isCompact_closedBall _ _) hBj z) •
      (complexFibreCanonicalUnitCoefficient C σ hSmooth j z *
        (z / (Real.exp b : ℂ)) ^ n) = _
    rw [chartCompactTargetCutoff_eq_one Ω B
      (isCompact_closedBall _ _) hBj hz, one_smul]
  have hcore :
      complexFibreScalarOpenUnitCoreEquiv C σ hSmooth f =
        complexFibreGlobalChartTest C σ hSmooth O j t :=
    (complexFibreScalarOpenUnitCoreEquiv C σ hSmooth).apply_symm_apply _
  have heval := complexFibreScalarOpenUnitCore_coefficient
    C σ hSmooth f j z hzt
  rw [hcore] at heval
  simp only [complexFibreOriginalLineCoefficient, dif_pos hzt] at heval
  rw [complexFibreGlobalChartTest_apply_self
    C σ hSmooth O j t z hzt] at heval
  have heq :
      complexFibreCanonicalUnitCoefficient C σ hSmooth j z *
        f.val ((complexFibreLineFrameChart C σ hSmooth O j).symm z) =
      complexFibreCanonicalUnitCoefficient C σ hSmooth j z *
        (z / (Real.exp b : ℂ)) ^ n := by
    exact heval.symm.trans hCut
  exact mul_left_cancel₀ hunit heq

/-- The explicit planar normalized monomial has a genuine smooth real
part. Its trace is the concrete Cartesian real Fourier test, not a
postulated periodic boundary function. -/
def realPlaneCircleMonomial (b : ℝ) (n : ℕ) :
    Plane → ℝ := fun p =>
  ((complexCoordinate p / (Real.exp b : ℂ)) ^ n).re

theorem realPlaneCircleMonomial_smooth (b : ℝ) (n : ℕ) :
    ContDiff ℝ 2 (realPlaneCircleMonomial b n) := by
  have hcomplex : ContDiff ℝ 2 (fun p : Plane =>
      (complexCoordinate p / (Real.exp b : ℂ)) ^ n) := by
    fun_prop
  exact Complex.reCLM.contDiff.comp hcomplex

/-- The ORIGINAL globally smooth scalar's genuine Haar-L² real
circle trace is exactly the trace of the explicit normalized
Cartesian polynomial, for every nonnegative Fourier frequency n. -/
theorem complexFibreOriginalCircleMonomialScalar_realTrace_eq_plane
    (j : ComplexFibreLineFrameChartIndex C σ O) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (n : ℕ) :
    complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj
      (complexFibreOriginalCircleMonomialScalar
        C σ hSmooth j b hBj n) =
      roundDiskTrace (realPlaneCircleMonomial b n)
        (realPlaneCircleMonomial_smooth b n) b := by
  let f := complexFibreOriginalCircleMonomialScalar
    C σ hSmooth j b hBj n
  let r := complexFibreSmoothScalarRealPart C σ hSmooth f
  have hr : ∀ p, (r.val p).im = 0 :=
    complexFibreSmoothScalarRealPart_im C σ hSmooth f
  change roundDiskTrace
      (complexFibreScalarRealDiskField C σ hSmooth r j b hBj)
      (complexFibreScalarRealDiskField_smooth C σ hSmooth r j b hBj) b =
    roundDiskTrace (realPlaneCircleMonomial b n)
      (realPlaneCircleMonomial_smooth b n) b
  apply roundDiskTrace_congr_circle_values
  intro θ
  let z := complexCoordinate (logPolar (b, θ))
  have hzrad : ‖z‖ = Real.exp b := by
    dsimp only [z]
    rw [norm_complexCoordinate, roundRadius,
      logPolar_radius_sq, two_mul, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have hz : z ∈ Metric.closedBall (0 : ℂ) (Real.exp b) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hzrad.le
  have heq := complexFibreOriginalCircleMonomialScalar_closedDisk
    C σ hSmooth j b hBj n z hz
  rw [complexFibreScalarRealDiskField_circle_value
    C σ hSmooth r hr j b b le_rfl hBj θ]
  change (r.val
    ((complexFibreLineFrameChart C σ hSmooth O j).symm z)).re =
    (((z / (Real.exp b : ℂ)) ^ n)).re
  rw [complexFibreSmoothScalarRealPart_apply, Complex.ofReal_re, heq]

end ArithCoh.Archimedean
end
