module

public import RequestProject.Archimedean.ComplexFibreScalarCircleMass
public import RequestProject.Archimedean.ComplexFibreSmoothScalarRealLaplacian
public import RequestProject.Archimedean.WentworthLogPolarRadialEnergyIntegral

set_option autoImplicit false

/-!
# Radial trace-energy inequality on the original complex fibre

The boundary values are evaluations of an original globally smooth real
scalar in the original frame chart. The right side uses the *constructed*
real Cartesian disk field. Equality with the actual circle values comes
from the previously proved geometric cutoff-germ theorem; no abstract
collar extension is inserted as an assumption.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology

namespace ArithCoh.Archimedean
open WentworthCollar

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarRadialEnergyTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- The squared difference of values of a genuine real smooth scalar on two
original coordinate circles is bounded by the actual radial Cartesian
energy integral, with the correct logarithmic Jacobian exp(2t). -/
theorem complexFibreSmoothScalar_real_circle_radial_energy_bound
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (hf : ∀ p, (f.val p).im = 0)
    (j : ComplexFibreLineFrameChartIndex C σ O) (a b θ : ℝ)
    (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    ((f.val ((complexFibreLineFrameChart C σ hSmooth O j).symm
      (complexCoordinate (logPolar (b, θ))))).re -
      (f.val ((complexFibreLineFrameChart C σ hSmooth O j).symm
        (complexCoordinate (logPolar (a, θ))))).re) ^ 2 ≤
        (b - a) * (∫ t in a..b, Real.exp (2 * t) *
          energy (complexFibreScalarRealDiskField C σ hSmooth f j b hBj)
            (logPolar (t, θ))) := by
  have hb := logPullback_radial_difference_sq_le_cartesian_energy
    (complexFibreScalarRealDiskField_smooth C σ hSmooth f j b hBj)
    a b θ hab
  rw [complexFibreScalarRealDiskField_circle_value
        C σ hSmooth f hf j b b le_rfl hBj θ,
      complexFibreScalarRealDiskField_circle_value
        C σ hSmooth f hf j b a hab.le hBj θ] at hb
  exact hb

/-- Applying the actual real projection makes the same pointwise estimate
available for every original smooth complex scalar. -/
theorem complexFibreSmoothScalar_realPart_circle_radial_energy_bound
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (a b θ : ℝ)
    (hab : a < b)
    (hBj : Metric.closedBall (0 : ℂ) (Real.exp b) ⊆
      (complexFibreLineFrameChart C σ hSmooth O j).target) :
    (((complexFibreSmoothScalarRealPart C σ hSmooth f).val
      ((complexFibreLineFrameChart C σ hSmooth O j).symm
        (complexCoordinate (logPolar (b, θ))))).re -
     ((complexFibreSmoothScalarRealPart C σ hSmooth f).val
      ((complexFibreLineFrameChart C σ hSmooth O j).symm
        (complexCoordinate (logPolar (a, θ))))).re) ^ 2 ≤
        (b - a) * (∫ t in a..b, Real.exp (2 * t) *
          energy (complexFibreScalarRealDiskField C σ hSmooth
            (complexFibreSmoothScalarRealPart C σ hSmooth f) j b hBj)
            (logPolar (t, θ))) := by
  exact complexFibreSmoothScalar_real_circle_radial_energy_bound
    C σ hSmooth (complexFibreSmoothScalarRealPart C σ hSmooth f)
      (complexFibreSmoothScalarRealPart_im C σ hSmooth f) j a b θ hab hBj

end ArithCoh.Archimedean
end
