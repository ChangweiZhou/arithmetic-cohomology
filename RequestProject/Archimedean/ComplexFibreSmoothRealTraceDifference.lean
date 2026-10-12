module

public import RequestProject.Archimedean.ComplexFibreScalarSmoothGraphCore

set_option autoImplicit false

/-!
# Real-linear smooth trace differences bounded by the genuine scalar graph norm

The source is the original smooth scalar, mapped to the literal completed
scalar graph. The two boundary traces come from the already constructed
original circle trace map, not from a postulated Sobolev boundary operator.
Real projection is explicitly real-linear; complex-linearity is NOT claimed.

This file gives the exact bound needed to extend the trace difference
canonically to every point of the actual scalar closed Dolbeault graph.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local instance smoothRealTraceDifferenceTopology :
    TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ


/-- The original smooth real-part projection as a REAL-linear operator,
not incorrectly as a complex-linear operator. -/
def complexFibreSmoothScalarRealProjectionLinear :
    complexFibreSmoothScalarSubmodule C σ hSmooth →ₗ[ℝ]
      complexFibreSmoothScalarSubmodule C σ hSmooth where
  toFun := complexFibreSmoothScalarRealPart C σ hSmooth
  map_add' f g := by
    apply Subtype.ext
    funext p
    change (((f.val p + g.val p).re : ℝ) : ℂ) =
      ((f.val p).re : ℂ) + ((g.val p).re : ℂ)
    rw [Complex.add_re, Complex.ofReal_add]
  map_smul' r f := by
    apply Subtype.ext
    funext p
    change ((((r : ℝ) • f.val p).re : ℝ) : ℂ) =
      (r : ℝ) • ((f.val p).re : ℂ)
    simp [Complex.real_smul, Complex.mul_re]

/-- The actual smooth real circle-trace difference, retaining the original
frame chart and the original probability-Haar circle Hilbert space.
The map is real-linear, as required by the real-part projection. -/
def complexFibreSmoothScalarRealCircleTraceDifference
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (b : ℝ)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target)
    (a : ℝ) :
    complexFibreSmoothScalarSubmodule C σ hSmooth →ₗ[ℝ]
      WentworthCircle.H :=
  ((complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj b) -
    (complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj a)).comp
      (complexFibreSmoothScalarRealProjectionLinear C σ hSmooth)

/-- The exact normalization constant: its square is precisely the
global-Dolbeault-energy coefficient in the smooth collar estimate. -/
def complexFibreRealCircleTraceDifferenceConstant (a b : ℝ) : ℝ :=
  Real.sqrt ((2 * Real.pi)⁻¹ * ((b - a) * 4))

theorem complexFibreRealCircleTraceDifferenceConstant_nonneg
    (a b : ℝ) :
    0 ≤ complexFibreRealCircleTraceDifferenceConstant a b :=
  Real.sqrt_nonneg _

theorem complexFibreRealCircleTraceDifferenceConstant_sq
    (a b : ℝ) (hab : a ≤ b) :
    complexFibreRealCircleTraceDifferenceConstant a b ^ 2 =
      (2 * Real.pi)⁻¹ * ((b - a) * 4) := by
  change Real.sqrt ((2 * Real.pi)⁻¹ * ((b - a) * 4)) ^ 2 = _
  exact Real.sq_sqrt (mul_nonneg (by positivity)
    (mul_nonneg (sub_nonneg.mpr hab) (by norm_num)))

/-- The smooth real trace difference is bounded by the *actual*
Dolbeault graph norm, using the exact original scalar graph identity.
There are no scalar-density or trace compatibility hypotheses. -/
theorem complexFibreSmoothScalarRealCircleTraceDifference_norm_le_graph
    (P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (A : ComplexFibreSmoothAreaDensity C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf))
    (j : ComplexFibreLineFrameChartIndex C σ (SheafOfModules.unit C.X.ringCatSheaf)) (a b : ℝ)
    (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf) j).target)
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    ‖complexFibreSmoothScalarRealCircleTraceDifference C σ hSmooth j b hBj a f‖ ≤
      complexFibreRealCircleTraceDifferenceConstant a b *
        ‖complexFibreScalarSmoothGraphCore C σ hSmooth P A f‖ := by
  let c : ℝ := (2 * Real.pi)⁻¹ * ((b - a) * 4)
  let k : ℝ := complexFibreRealCircleTraceDifferenceConstant a b
  have hc : 0 ≤ c := by
    dsimp only [c]
    exact mul_nonneg (by positivity)
      (mul_nonneg (sub_nonneg.mpr hab.le) (by norm_num))
  have hk : 0 ≤ k := complexFibreRealCircleTraceDifferenceConstant_nonneg a b
  have hk2 : k ^ 2 = c := by
    simpa only [k, c] using
      complexFibreRealCircleTraceDifferenceConstant_sq a b hab.le
  have hE : complexFibreScalarDbarEnergy C σ hSmooth P f ≤
      ‖complexFibreScalarSmoothGraphCore C σ hSmooth P A f‖ ^ 2 := by
    rw [complexFibreScalarSmoothGraphCore_norm_sq C σ hSmooth P A f]
    exact le_add_of_nonneg_left
      (sq_nonneg ‖complexFibreSmoothScalarToAreaL2 C σ hSmooth P A f‖)
  have hTraceBound :=
    complexFibreSmoothScalar_realPart_circleTrace_difference_energy_le
      C σ hSmooth P A f j a b hab hBj
  have hsq :
      ‖complexFibreSmoothScalarRealCircleTraceDifference C σ hSmooth j b hBj a f‖ ^ 2 ≤
        c * ‖complexFibreScalarSmoothGraphCore C σ hSmooth P A f‖ ^ 2 := by
    change ‖complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj b
        (complexFibreSmoothScalarRealPart C σ hSmooth f) -
      complexFibreScalarCircleTraceLinearMap C σ hSmooth j b hBj a
        (complexFibreSmoothScalarRealPart C σ hSmooth f)‖ ^ 2 ≤ _
    calc
      _ ≤ (2 * Real.pi)⁻¹ * ((b - a) *
          (4 * complexFibreScalarDbarEnergy C σ hSmooth P f)) := hTraceBound
      _ = c * complexFibreScalarDbarEnergy C σ hSmooth P f := by
        dsimp [c]
        ring
      _ ≤ c * ‖complexFibreScalarSmoothGraphCore C σ hSmooth P A f‖ ^ 2 :=
        mul_le_mul_of_nonneg_left hE hc
  have hright :
      (k * ‖complexFibreScalarSmoothGraphCore C σ hSmooth P A f‖) ^ 2 =
        c * ‖complexFibreScalarSmoothGraphCore C σ hSmooth P A f‖ ^ 2 := by
    rw [mul_pow, hk2]
  rw [← hright] at hsq
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg _))).mp hsq

end ArithCoh.Archimedean
end
