module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarChartDatum
public import RequestProject.Archimedean.ComplexFibreSmoothRealCircleTraceCore
public import RequestProject.Archimedean.WentworthDiskModePartTrace

set_option autoImplicit false

/-!
# Every real Fourier mode component is a TRUE original smooth scalar trace

For every signed Fourier mode n, the original real and imaginary
component disk polynomials are smooth real Cartesian functions.
The exact chart-datum construction from the preceding module lifts
their original complex-valued real representatives to the ACTUAL
globally smooth scalar on the original compact complex fibre,
without introducing an abstract boundary extension hypothesis.

The original scalar restricted to the true geometric circle has
exactly the ordinary smooth disk-mode value, and therefore its
genuine probability-Haar complex L² trace is precisely
WentworthCollar.modePartH (Complex.reCLM or Complex.imCLM) n.

This creates the real Fourier mode generators of the ACTUAL
original surface trace range. Complex linear combinations must
not be used to assert real-range density; the latter requires
a separate real Hilbert subspace Fourier-density argument.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean
open WentworthCollar WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance smoothFourierDatumTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The original signed complex polynomial disk mode is genuinely
real-smooth to EVERY finite order, not merely C². The negative
Fourier frequencies use actual complex conjugation. -/
theorem diskMode_contDiff_infty (n : ℤ) (ε : ℝ) :
    ContDiff ℝ ∞ (diskMode n ε) := by
  cases n with
  | ofNat k =>
      change ContDiff ℝ ∞ (fun z : ℂ => (z / (ε : ℂ)) ^ k)
      exact (contDiff_id.div_const (ε : ℂ)).pow k
  | negSucc k =>
      change ContDiff ℝ ∞ (fun z : ℂ => Complex.conjCLE ((z / (ε : ℂ)) ^ (k + 1)))
      exact Complex.conjCLE.contDiff.comp
        ((contDiff_id.div_const (ε : ℂ)).pow (k + 1))

/-- Smooth ORIGINAL planar complex coefficient whose REAL part
is exactly the signed disk-mode component selected by L. -/
def complexFibreRealFourierPlaneDatum
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b : ℝ) : ℂ → ℂ :=
  fun z => (L (diskMode n (Real.exp b) z) : ℂ)

theorem complexFibreRealFourierPlaneDatum_contDiff
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (b : ℝ) :
    ContDiff ℝ ∞ (complexFibreRealFourierPlaneDatum L n b) :=
  Complex.ofRealCLM.contDiff.comp
    (L.contDiff.comp (diskMode_contDiff_infty n (Real.exp b)))

/-- Construct the ORIGINAL GLOBAL smooth scalar with a prescribed
real Fourier component on the circle of logarithmic radius b.
This uses original chart-test compactification and cancellation
of the actual canonical unit coefficient. -/
def complexFibreRealFourierSmoothScalar
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    complexFibreSmoothScalarSubmodule C σ hSmooth :=
  complexFibreSmoothScalarChartDatum C σ hSmooth j b hBj
    (complexFibreRealFourierPlaneDatum L n b)
    (complexFibreRealFourierPlaneDatum_contDiff L n b)

/-- The actual original geometric REAL boundary trace of the
globally smooth scalar is exactly the prescribed signed real
Fourier mode component, in the true probability-Haar circle H.
This is an equality of elements of L², not just pointwise data. -/
theorem complexFibreRealFourierSmoothScalar_realCircleTrace_eq
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    complexFibreSmoothScalarRealCircleTraceAt
      C σ hSmooth j b hBj
        (complexFibreRealFourierSmoothScalar C σ hSmooth j b hBj L n) =
      modePartH L n := by
  let f := complexFibreRealFourierSmoothScalar C σ hSmooth j b hBj L n
  let r := complexFibreSmoothScalarRealPart C σ hSmooth f
  let u := complexFibreScalarRealDiskField C σ hSmooth r j b hBj
  let v := diskModePart L n (Real.exp b)
  have hu : ContDiff ℝ 2 u :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth r j b hBj
  have hv : ContDiff ℝ 2 v :=
    diskModePart_contDiff L n (Real.exp b)
  have hval : ∀ θ : ℝ, logPullback u (b, θ) = logPullback v (b, θ) := by
    intro θ
    let z : ℂ := complexCoordinate (logPolar (b, θ))
    have hzrad : ‖z‖ = Real.exp b := by
      dsimp [z]
      rw [norm_complexCoordinate, roundRadius, logPolar_radius_sq,
        two_mul, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    have hz : z ∈ Metric.closedBall (0 : ℂ) (Real.exp b) := by
      simpa only [Metric.mem_closedBall, dist_zero_right, hzrad] using le_rfl
    have hDatum := complexFibreSmoothScalarChartDatum_apply
      C σ hSmooth j b hBj
      (complexFibreRealFourierPlaneDatum L n b)
      (complexFibreRealFourierPlaneDatum_contDiff L n b) z hz
    have hCircle := complexFibreScalarRealDiskField_circle_value
      C σ hSmooth r
      (complexFibreSmoothScalarRealPart_im C σ hSmooth f)
      j b b le_rfl hBj θ
    change logPullback u (b, θ) =
      (r.val ((complexFibreLineFrameChart C σ hSmooth O j).symm z)).re at hCircle
    rw [hCircle, complexFibreSmoothScalarRealPart_apply, Complex.ofReal_re]
    simpa only [f, complexFibreRealFourierSmoothScalar,
      complexFibreRealFourierPlaneDatum, Complex.ofReal_re,
      v, diskModePart, logPullback, Function.comp_apply, z] using
      congrArg Complex.re hDatum
  have hTr := roundDiskTrace_congr_circle_values u v hu hv b hval
  change complexFibreSmoothScalarRealCircleTraceAt C σ hSmooth j b hBj f =
    roundDiskTrace v hv b at hTr
  exact hTr.trans (roundDiskTrace_diskModePart L n b)

end ArithCoh.Archimedean
end
