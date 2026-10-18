module

public import RequestProject.Archimedean.WentworthNormalTraceGerm
public import RequestProject.Archimedean.ComplexFibreScalarRealChartExtension

set_option autoImplicit false

/-!
# Genuine original geometric exterior normal is cutoff independent

The real compact-chart extensions formed using two different closed
coordinate disks agree with the SAME original smooth scalar on
genuine neighborhoods of each point of the smaller circle. Their
first derivatives therefore agree; the real Haar-L² outward normal
trace is independent of the auxiliary cutoff radius. This is a
fact about the actual original complex fibre, not a Fourier model.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean
open WentworthCollar WentworthCircle

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance smoothNormalCutoffTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The TWO literal original smooth disk fields agree as germs after
logarithmic polar pullback along every point of the smaller circle.
This is stronger than equal boundary values: it implies equal normal
and tangential derivatives. -/
theorem complexFibreScalarRealDiskField_logPullback_germ_cutoff_eq
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (θ : ℝ) :
    logPullback (complexFibreScalarRealDiskField C σ hSmooth f j a hAj)
      =ᶠ[𝓝 (a, θ)]
    logPullback (complexFibreScalarRealDiskField C σ hSmooth f j b hBj) := by
  let z : ℂ := complexCoordinate (logPolar (a, θ))
  have hr : ‖z‖ = Real.exp a := by
    dsimp [z]
    rw [norm_complexCoordinate, roundRadius, logPolar_radius_sq,
      two_mul, Real.exp_add, Real.sqrt_mul_self (Real.exp_pos _).le]
  have hzA : z ∈ Metric.closedBall (0 : ℂ) (Real.exp a) := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hr] using
      (le_refl (Real.exp a))
  have hzB : z ∈ Metric.closedBall (0 : ℂ) (Real.exp b) := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hr] using
      Real.exp_le_exp.mpr hab
  let gA := complexFibreScalarRealChartExtension C σ hSmooth f j
    (Metric.closedBall 0 (Real.exp a)) (isCompact_closedBall _ _) hAj
  let gB := complexFibreScalarRealChartExtension C σ hSmooth f j
    (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj
  have hA : (fun w : ℂ => (gA w : ℂ)) =ᶠ[𝓝 z]
      complexFibreScalarInChart C σ hSmooth f.val j.center :=
    (complexFibreScalarRealChartExtension_germ C σ hSmooth f hf j
      (Metric.closedBall 0 (Real.exp a)) (isCompact_closedBall _ _) hAj).filter_mono
        (nhds_le_nhdsSet hzA)
  have hB : (fun w : ℂ => (gB w : ℂ)) =ᶠ[𝓝 z]
      complexFibreScalarInChart C σ hSmooth f.val j.center :=
    (complexFibreScalarRealChartExtension_germ C σ hSmooth f hf j
      (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj).filter_mono
        (nhds_le_nhdsSet hzB)
  have hReal : gA =ᶠ[𝓝 z] gB := by
    filter_upwards [hA.trans hB.symm] with w hw
    simpa only [Complex.ofReal_re] using congrArg Complex.re hw
  have hψ : Continuous (fun p : Plane => complexCoordinate (logPolar p)) :=
    complexCoordinate.continuous.comp (contDiff_logPolar 1).continuous
  have hPulled := hReal.comp_tendsto (hψ.tendsto (a, θ))
  change logPullback (complexFibreScalarRealDiskField C σ hSmooth f j a hAj)
    =ᶠ[𝓝 (a, θ)]
    logPullback (complexFibreScalarRealDiskField C σ hSmooth f j b hBj) at hPulled
  exact hPulled

/-- The genuine probability-Haar longitudinal derivative on the INNER
physical circle is independent of the radius of the cutoff used
to construct the globally smooth auxiliary Cartesian disk field. -/
theorem complexFibreScalarRealDiskField_longitudinalTrace_cutoff_eq
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    let u := complexFibreScalarRealDiskField C σ hSmooth f j a hAj
    let v := complexFibreScalarRealDiskField C σ hSmooth f j b hBj
    longitudinalTrace (logPullback u)
      (contDiff_logPullback (complexFibreScalarRealDiskField_smooth
        C σ hSmooth f j a hAj)) (logPullback_periodic u) a =
    longitudinalTrace (logPullback v)
      (contDiff_logPullback (complexFibreScalarRealDiskField_smooth
        C σ hSmooth f j b hBj)) (logPullback_periodic v) a := by
  dsimp only
  exact longitudinalTrace_congr_circle_germs
    (logPullback (complexFibreScalarRealDiskField C σ hSmooth f j a hAj))
    (logPullback (complexFibreScalarRealDiskField C σ hSmooth f j b hBj))
    (contDiff_logPullback (complexFibreScalarRealDiskField_smooth
      C σ hSmooth f j a hAj))
    (contDiff_logPullback (complexFibreScalarRealDiskField_smooth
      C σ hSmooth f j b hBj))
    (logPullback_periodic (complexFibreScalarRealDiskField C σ hSmooth f j a hAj))
    (logPullback_periodic (complexFibreScalarRealDiskField C σ hSmooth f j b hBj))
    a (complexFibreScalarRealDiskField_logPullback_germ_cutoff_eq
      C σ hSmooth f hf j a b hab hAj hBj)

/-- The actual original CARTESIAN outward normal in Haar-L² is
independent of the compact chart cutoff. No harmonicity is required;
C² smoothness and genuine germ equality suffice. -/
theorem complexFibreScalarRealDiskField_normalTrace_cutoff_eq
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    roundDiskNormalTrace
      (complexFibreScalarRealDiskField C σ hSmooth f j a hAj)
      (complexFibreScalarRealDiskField_smooth C σ hSmooth f j a hAj) a =
    roundDiskNormalTrace
      (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
      (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj) a := by
  exact roundDiskNormalTrace_congr_circle_germs
    (complexFibreScalarRealDiskField C σ hSmooth f j a hAj)
    (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
    (complexFibreScalarRealDiskField_smooth C σ hSmooth f j a hAj)
    (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj)
    a (complexFibreScalarRealDiskField_logPullback_germ_cutoff_eq
      C σ hSmooth f hf j a b hab hAj hBj)

/-- Exactly the ORIGINAL geometric radius-scaled EXTERIOR normal
at the inner circle, computed using the larger cutoff's disk field.
The negative disk-outward sign and physical radius exp(a) remain. -/
theorem complexFibreSmoothExteriorScaledNormalAt_cutoff_eq
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O)
    (a b : ℝ) (hab : a ≤ b)
    (hAj : Metric.closedBall (0 : ℂ) (Real.exp a) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    complexFibreSmoothExteriorScaledNormalAt C σ hSmooth j a hAj f =
      (Real.exp a : ℂ) •
        (-roundDiskNormalTrace
          (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
          (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj) a) := by
  change (Real.exp a : ℂ) •
      (-roundDiskNormalTrace
        (complexFibreScalarRealDiskField C σ hSmooth f j a hAj)
        (complexFibreScalarRealDiskField_smooth C σ hSmooth f j a hAj) a) = _
  rw [complexFibreScalarRealDiskField_normalTrace_cutoff_eq
    C σ hSmooth f hf j a b hab hAj hBj]

end ArithCoh.Archimedean
end
