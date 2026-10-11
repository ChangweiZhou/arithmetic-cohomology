module

public import RequestProject.Archimedean.ComplexFibreScalarRealDiskIntegrals
public import RequestProject.Archimedean.ComplexFibreSmoothScalarLaplacian
public import RequestProject.Archimedean.WentworthLogPolarLaplacian

set_option autoImplicit false

/-! Actual original harmonicity off an inner coordinate disk implies the
literal logarithmic-collar PDE for the constructed Cartesian representative. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
open WentworthCollar
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarExteriorCollarHarmonicTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- Vanishing of the actual original smooth scalar Laplacian gives vanishing
of the literal Hessian trace at each genuine chart point. -/
theorem complexFibreSmoothScalar_coordinate_laplacian_zero
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hzero : (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val
      ((complexFibreLineFrameChart C σ hSmooth O j).symm z) = 0) :
    localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f.val j.center) z = 0 := by
  have h := complexFibreSmoothScalarLaplacian_in_chart C σ hSmooth A f j z hz
  change (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val
    ((complexFibreLineFrameChart C σ hSmooth O j).symm z) = _ at h
  rw [hzero] at h
  have hA : (A.weight j z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (A.positive j z hz).ne'
  exact (mul_eq_zero.mp h.symm).resolve_left (neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero (by norm_num) hA)))

/-- Both radii and both actual coordinate changes are retained. The premise
is vanishing of the original constructed Laplacian on the closed exterior of
the inner open disk, including the inner boundary. -/
theorem complexFibreSmoothScalar_exterior_logCollar_harmonic
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (a b : ℝ) (hab : a ≤ b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hzero : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm ''
      Metric.ball (0 : ℂ) (Real.exp a) →
        (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0) :
    ∀ p ∈ Icc (a, 0) (b, 2 * Real.pi),
      laplace (logPullback (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)) p = 0 := by
  intro p hp
  let φ := complexFibreLineFrameChart C σ hSmooth O j
  let z := complexCoordinate (logPolar p)
  have hr : ‖z‖ = Real.exp p.1 := by
    rw [norm_complexCoordinate, roundRadius, logPolar_radius_sq, two_mul, Real.exp_add,
      Real.sqrt_mul_self (Real.exp_pos _).le]
  have hzB : z ∈ Metric.closedBall (0 : ℂ) (Real.exp b) := by
    simpa only [Metric.mem_closedBall, dist_zero_right, hr] using Real.exp_le_exp.mpr hp.2.1
  have hza : Real.exp a ≤ ‖z‖ := by rw [hr]; exact Real.exp_le_exp.mpr hp.1.1
  have hz : z ∈ φ.target := hBj hzB
  have hout : φ.symm z ∉ φ.symm '' Metric.ball (0 : ℂ) (Real.exp a) := by
    rintro ⟨w, hw, he⟩
    have hwB : w ∈ Metric.closedBall (0 : ℂ) (Real.exp b) :=
      Metric.closedBall_subset_closedBall (Real.exp_le_exp.mpr hab) (Metric.ball_subset_closedBall hw)
    have hwz : w = z := by
      calc
        w = φ (φ.symm w) := (φ.right_inv (hBj hwB)).symm
        _ = φ (φ.symm z) := congrArg φ he
        _ = z := φ.right_inv hz
    subst w
    exact (not_lt_of_ge hza) (by simpa only [Metric.mem_ball, dist_zero_right] using hw)
  have hl := complexFibreSmoothScalar_coordinate_laplacian_zero C σ hSmooth A f j z hz
    (hzero (φ.symm z) hout)
  have he := complexFibreScalarRealChartExtension_laplacian C σ hSmooth f hf j
    (Metric.closedBall 0 (Real.exp b)) (isCompact_closedBall _ _) hBj (logPolar p) hzB
  apply laplace_logPullback_eq_zero (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj)
  exact Complex.ofReal_eq_zero.mp (he.symm.trans hl)

end ArithCoh.Archimedean
end
