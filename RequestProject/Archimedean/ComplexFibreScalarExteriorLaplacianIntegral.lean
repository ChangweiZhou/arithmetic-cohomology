module

public import RequestProject.Archimedean.ComplexFibreSmoothScalarGreenIdentity
public import RequestProject.Archimedean.ComplexFibreScalarHolomorphicConstants
public import RequestProject.Archimedean.ComplexFibreGlobalAreaCompactChart

set_option autoImplicit false

/-! The zero-average conservation law for the genuine smooth scalar Laplacian
and its actual compact coordinate bulk. The original constant scalar is used
as a test in the proved sesquilinear Green identity. No zero-mode compatibility
is supplied as an assumption. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped ContDiff Topology
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance scalarExteriorLaplacianIntegralTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance scalarExteriorLaplacianIntegralMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance scalarExteriorLaplacianIntegralBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

/-- The genuine constructed smooth scalar Laplacian has zero integral,
because the actual constant one has zero Dolbeault differential. -/
theorem complexFibreSmoothScalarLaplacian_integral_zero
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth) :
    (∫ p, (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p
      ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) = 0 := by
  have h := complexFibreSmoothScalarLaplacian_green_integral C σ hSmooth P A
    (complexFibreSmoothScalarConstant C σ hSmooth 1) f
  rw [complexFibreSmoothScalarConstant_dbar,
    complexFibreIntegratedScalarFormPairing_eq_unitInner, map_zero, inner_zero_left] at h
  change (∫ p, star (1 : ℂ) * (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p
    ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) = 0 at h
  simpa only [star_one, one_mul] using h

include P

/-- If the original smooth scalar is harmonic on the genuine exterior,
its literal compact coordinate Laplacian bulk has zero integral. -/
theorem complexFibreSmoothScalar_exterior_laplacian_integral_zero
    (f : complexFibreSmoothScalarSubmodule C σ hSmooth)
    (j : ComplexFibreLineFrameChartIndex C σ O) (B : Set ℂ) (hB : IsCompact B)
    (hBj : B ⊆ (complexFibreLineFrameChart C σ hSmooth O j).target)
    (hzero : ∀ p, p ∉ (complexFibreLineFrameChart C σ hSmooth O j).symm '' B →
      (complexFibreSmoothScalarLaplacian C σ hSmooth A f).val p = 0) :
    (∫ z in B, localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f.val j.center) z) = 0 := by
  let φ := complexFibreLineFrameChart C σ hSmooth O j
  let LF := complexFibreSmoothScalarLaplacian C σ hSmooth A f
  have hbulk : (∫ p, LF.val p ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) =
      -(1 / 4 : ℂ) * ∫ z in B,
        localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f.val j.center) z := by
    calc
      _ = ∫ p in φ.symm '' B, LF.val p
          ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A :=
        (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).symm
      _ = ∫ z in B, (A.weight j z : ℂ) * LF.val (φ.symm z) :=
        complexFibreGlobalAreaMeasure_compact_chart_integral C σ hSmooth O P A LF.val
          (complexFibreSmoothScalar_continuous C σ hSmooth LF) j B hB hBj
      _ = ∫ z in B, -(1 / 4 : ℂ) *
          localEuclideanLaplacian (complexFibreScalarInChart C σ hSmooth f.val j.center) z := by
        apply setIntegral_congr_fun hB.isClosed.measurableSet
        intro z hz
        have hl := complexFibreSmoothScalarLaplacian_in_chart C σ hSmooth A f j z (hBj hz)
        change LF.val (φ.symm z) = _ at hl
        dsimp only
        rw [hl]
        have hA : (A.weight j z : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (A.positive j z (hBj hz)).ne'
        field_simp [hA]
      _ = _ := integral_const_mul _ _
  have hz := complexFibreSmoothScalarLaplacian_integral_zero C σ hSmooth P A f
  change (∫ p, LF.val p ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) = 0 at hz
  rw [hbulk] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by norm_num)

end ArithCoh.Archimedean
end
