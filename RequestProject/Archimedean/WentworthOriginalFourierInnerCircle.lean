module

public import RequestProject.Archimedean.ComplexFibreRealFourierSmoothScalar
public import RequestProject.Archimedean.ComplexFibreScalarCircleTraceLinear
public import RequestProject.Archimedean.ComplexFibreSmoothCircleTraceCutoffIndependence
public import RequestProject.Archimedean.WentworthDiskModePartTrace
public import RequestProject.Archimedean.WentworthCircleTraceLinear

set_option autoImplicit false

/-!
# ORIGINAL compact-surface smooth Fourier datum on a SMALLER inner circle

The previous original chart-test construction normalized a Fourier
component at the outer log radius b. Its values at an arbitrary
smaller log radius a≤b were not explicitly attached.

Here we prove that the ORIGINAL globally smooth scalar's real trace
on that inner physical circle equals

    exp((a-b)*|n|) times the genuine cosine/sine mode.

Thus the global source datum has NO unwanted high-frequency modes
at a. Together with disk restriction of the original minimizer this
is the desired inner Dirichlet datum for the high-mode harmonic
annulus damping estimates.

The resulting theorem concerns the original smooth datum, not
yet the unsmoothed minimizer's harmonic representative at a.
No Lean compilation or kernel audit has been run.
-/

@[expose] public noncomputable section

namespace ArithCoh.Archimedean.WentworthCollar

open WentworthCircle

/-- The actual Cartesian disk-mode real component at radius exp(a)
is a scalar multiple of the genuine Haar real cosine/sine Fourier
mode, even when normalized using the DIFFERENT radius exp(b). -/
theorem roundDiskTrace_diskModePart_inner_radius
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) (a b : ℝ) :
    roundDiskTrace (diskModePart L n (Real.exp b))
      (diskModePart_contDiff L n (Real.exp b)) a =
      (Real.exp (a - b) ^ n.natAbs : ℝ) • modePartH L n := by
  let r : ℝ := Real.exp (a - b) ^ n.natAbs
  let u := diskModePart L n (Real.exp b)
  let w := diskModePart L n (Real.exp a)
  have hu : ContDiff ℝ 2 u := diskModePart_contDiff L n (Real.exp b)
  have hw : ContDiff ℝ 2 w := diskModePart_contDiff L n (Real.exp a)
  have hCircle (θ : ℝ) :
      logPullback u (a, θ) =
      logPullback (r • w) (a, θ) := by
    change L (diskMode n (Real.exp b)
      (complexCoordinate (logPolar (a, θ)))) =
      r * L (diskMode n (Real.exp a)
        (complexCoordinate (logPolar (a, θ))))
    rw [complexCoordinate_logPolar,
      diskMode_polar n (Real.exp b) (Real.exp a),
      diskMode_boundary n (Real.exp a) (Real.exp_ne_zero a)]
    rw [map_smul]
    dsimp only [r]
    rw [Real.exp_sub]
    simp only [smul_eq_mul]
  have hTr := roundDiskTrace_congr_circle_values
    u (r • w) hu (hw.const_smul r) a hCircle
  calc
    roundDiskTrace (diskModePart L n (Real.exp b))
        (diskModePart_contDiff L n (Real.exp b)) a =
        roundDiskTrace (r • w) (hw.const_smul r) a := hTr
    _ = r • roundDiskTrace w hw a :=
      roundDiskTrace_real_smul r w hw a
    _ = (Real.exp (a - b) ^ n.natAbs : ℝ) • modePartH L n := by
      rw [roundDiskTrace_diskModePart]
      rfl

end ArithCoh.Archimedean.WentworthCollar

namespace ArithCoh.Archimedean

open WentworthCircle WentworthCollar

variable {K : Type} [Field K] [NumberField K]
    (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
    (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance originalFourierInnerCircleTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The ORIGINAL globally smooth scalar Fourier test, normalized at
b, has EXACTLY the same radial Fourier scaling at every a≤b,
with no hidden canonical-unit weight. The test is a real component
of the original smooth scalar on the compact complex fibre. -/
theorem complexFibreRealFourierSmoothScalar_innerCircle_trace
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (L : ℂ →L[ℝ] ℝ) (n : ℤ) :
    complexFibreScalarCircleTraceLinearMap
        C σ hSmooth j b hBj a
        (complexFibreSmoothScalarRealPart C σ hSmooth
          (complexFibreRealFourierSmoothScalar
            C σ hSmooth j b hBj L n)) =
      (Real.exp (a - b) ^ n.natAbs : ℝ) • modePartH L n := by
  let f := complexFibreRealFourierSmoothScalar
    C σ hSmooth j b hBj L n
  let r := complexFibreSmoothScalarRealPart C σ hSmooth f
  let u := complexFibreScalarRealDiskField C σ hSmooth r j b hBj
  let v := diskModePart L n (Real.exp b)
  have hu : ContDiff ℝ 2 u :=
    complexFibreScalarRealDiskField_smooth C σ hSmooth r j b hBj
  have hv : ContDiff ℝ 2 v := diskModePart_contDiff L n (Real.exp b)
  have hCircle (θ : ℝ) :
      logPullback u (a, θ) = logPullback v (a, θ) := by
    let z : ℂ := complexCoordinate (logPolar (a, θ))
    have hzrad : ‖z‖ = Real.exp a := by
      dsimp [z]
      rw [norm_complexCoordinate, roundRadius, logPolar_radius_sq,
        two_mul, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
    have hz : z ∈ Metric.closedBall (0 : ℂ) (Real.exp b) := by
      have hrad : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr hab
      simpa only [Metric.mem_closedBall, dist_zero_right, hzrad] using hrad
    have hDatum := complexFibreSmoothScalarChartDatum_apply
      C σ hSmooth j b hBj
      (complexFibreRealFourierPlaneDatum L n b)
      (complexFibreRealFourierPlaneDatum_contDiff L n b) z hz
    have hOriginal := complexFibreScalarRealDiskField_circle_value
      C σ hSmooth r
      (complexFibreSmoothScalarRealPart_im C σ hSmooth f)
      j b a hab hBj θ
    change logPullback u (a, θ) =
      (r.val ((complexFibreLineFrameChart C σ hSmooth O j).symm z)).re
      at hOriginal
    rw [hOriginal, complexFibreSmoothScalarRealPart_apply,
      Complex.ofReal_re, hDatum]
    rfl
  have hTrace := roundDiskTrace_congr_circle_values u v hu hv a hCircle
  change roundDiskTrace u hu a =
    (Real.exp (a - b) ^ n.natAbs : ℝ) • modePartH L n
  exact hTrace.trans (roundDiskTrace_diskModePart_inner_radius L n a b)

end ArithCoh.Archimedean
end
