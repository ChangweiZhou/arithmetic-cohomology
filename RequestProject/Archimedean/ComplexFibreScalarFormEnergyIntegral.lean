module

public import RequestProject.Archimedean.ComplexFibreScalarFormEnergyDensity
public import RequestProject.Archimedean.ComplexFibreScalarAreaL2

/-! The actual nonnegative form-energy density integrates over the original
geometric area measure to the original finite-partition scalar-form pairing.
This is the global integrable density required for chart-domain subtraction. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory
open ArithCoh.Curves
open scoped Topology ComplexConjugate
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarFormEnergyIntegralTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
local instance complexFibreScalarFormEnergyIntegralMeasurable : MeasurableSpace (ComplexRationalPoint C σ) :=
  borel (ComplexRationalPoint C σ)
local instance complexFibreScalarFormEnergyIntegralBorel : BorelSpace (ComplexRationalPoint C σ) := ⟨rfl⟩
variable (P : ComplexFibreFiniteFramePartition C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth (SheafOfModules.unit C.X.ringCatSheaf))

theorem complexFibreScalarFormEnergyDensity_integrable
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    Integrable (complexFibreScalarFormEnergyDensity C σ hSmooth A form).val
      (complexFibreGlobalAreaMeasure C σ hSmooth O P A) :=
  complexFibreGlobalAreaMeasure_integrable C σ hSmooth O P A _
    (complexFibreSmoothScalar_continuous C σ hSmooth _)

/-- The literal global area integral recovers the original scalar-form energy;
no chart-density compatibility or equality of integrals is assumed. -/
theorem complexFibreScalarFormEnergyDensity_integral
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    (∫ p, (complexFibreScalarFormEnergyDensity C σ hSmooth A form).val p
      ∂complexFibreGlobalAreaMeasure C σ hSmooth O P A) =
        complexFibreIntegratedScalarFormPairing C σ hSmooth P form form := by
  classical
  rw [complexFibreGlobalAreaMeasure_integral_complex C σ hSmooth O P A _
    (complexFibreSmoothScalar_continuous C σ hSmooth _)]
  unfold complexFibreIntegratedScalarFormPairing
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i.val).target
  · have h := complexFibreScalarFormEnergyDensity_in_chart C σ hSmooth A form i.val z hz
    change (complexFibreScalarFormEnergyDensity C σ hSmooth A form).val
      ((complexFibreLineFrameChart C σ hSmooth O i.val).symm z) = _ at h
    rw [h]
    unfold complexFibreScalarFormEnergyCoefficient complexFibreSupportedScalarFormPairingDensity
    rw [Complex.normSq_eq_conj_mul_self]
    have hA : (A.weight i.val z : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (A.positive i.val z hz).ne'
    field_simp [hA]
    simp only [Complex.star_def]
    ring
  · simp only [complexFibreSupportedScalarFormPairingDensity,
      complexFibrePartitionChartWeight, if_neg hz, Complex.ofReal_zero, zero_mul]

end ArithCoh.Archimedean
