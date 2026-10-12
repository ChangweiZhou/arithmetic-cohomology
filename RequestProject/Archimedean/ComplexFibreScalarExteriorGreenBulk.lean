module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarGreenIdentity
public import RequestProject.Archimedean.ComplexFibreScalarFormExteriorEnergy

set_option autoImplicit false

/-! Actual compact-cap subtraction of the original smooth scalar Green
identity. Only literal vanishing of the constructed smooth Laplacian outside
the coordinate region is assumed; neither Green equality nor energy positivity
is supplied. This consumer retains the unpublished original Green dependency
until its chart-test-decomposition publication hold is cleared. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory Filter
open ArithCoh.Curves
open scoped Topology
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance exteriorGreenBulkTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance exteriorGreenBulkMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance exteriorGreenBulkBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- The actual global Green integral localizes to the compact coordinate
region and retains exactly the original negative quarter-Laplacian factor. -/
theorem complexFibreSmoothScalar_green_compact_bulk
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hzero : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm '' B →
      (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0) :
    complexFibreIntegratedScalarFormPairing C σ hSmooth P
        (complexFibreGlobalScalarDbar C σ hSmooth f) (complexFibreGlobalScalarDbar C σ hSmooth f) =
      -(1 / 4 : ℂ) * ∫ z in B,
        star (complexFibreScalarInChart C σ hSmooth f.val j.center z) *
          localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f.val j.center) z := by
  let φ := complexFibreLineFrameChart C σ hSmooth O j
  let S := φ.symm '' B
  let LF := complexFibreSmoothScalarLaplacian C σ hSmooth A f
  let F := fun p => star (f.val p) * LF.val p
  have hF : Continuous F :=
    (complexFibreSmoothScalar_continuous C σ hSmooth f).star.mul
      (complexFibreSmoothScalar_continuous C σ hSmooth LF)
  rw [← complexFibreSmoothScalarLaplacian_green_integral C σ hSmooth P A f f]
  change (∫ p, F p ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) = _
  calc
    _ = ∫ p in S, F p ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro p hp
      change star (f.val p) * LF.val p = 0
      rw [hzero p hp, mul_zero]
    _ = ∫ z in B, (A.weight j z : ℂ) * F (φ.symm z) :=
      complexFibreGlobalAreaMeasure_compact_chart_integral C σ hSmooth O P A F hF j B hB hBj
    _ = ∫ z in B, -(1 / 4 : ℂ) *
        (star (complexFibreScalarInChart C σ hSmooth f.val j.center z) *
          localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f.val j.center) z) := by
      apply setIntegral_congr_fun hB.isClosed.measurableSet
      intro z hz
      have hL := complexFibreSmoothScalarLaplacian_in_chart C σ hSmooth A f j z (hBj hz)
      change LF.val (φ.symm z) = _ at hL
      change (A.weight j z : ℂ) * (star (f.val (φ.symm z)) * LF.val (φ.symm z)) = _
      rw [hL]
      change (A.weight j z : ℂ) *
        (star (complexFibreScalarInChart C σ hSmooth f.val j.center z) * _) = _
      have hA : (A.weight j z : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (A.positive j z (hBj hz)).ne'
      field_simp [hA]
      <;> ring
    _ = _ := integral_const_mul _ _

/-- Exact total-minus-disk subtraction, now expressed using the literal
coordinate Laplacian rather than a supplied total-energy identity. -/
theorem complexFibreSmoothScalar_exterior_green_bulk
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hzero : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm '' B →
      (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0) :
    (∫ p in ((complexFibreLineFrameChart C σ hSmooth O j).symm '' B)ᶜ,
      (complexFibreScalarFormEnergyDensity C σ hSmooth A
        (complexFibreGlobalScalarDbar C σ hSmooth f)).val p
      ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) =
      -(1 / 4 : ℂ) * (∫ z in B,
        star (complexFibreScalarInChart C σ hSmooth f.val j.center z) *
          localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f.val j.center) z) -
        ∫ z in B, (Complex.normSq (complexFibreOriginalScalarFormCoefficient C σ hSmooth
          (complexFibreGlobalScalarDbar C σ hSmooth f) j z) : ℂ) := by
  rw [complexFibreScalarFormEnergyDensity_exterior_integral C σ hSmooth P A _ j B hB hBj,
    complexFibreSmoothScalar_green_compact_bulk C σ hSmooth P A f j B hB hBj hzero]

end ArithCoh.Archimedean
end
