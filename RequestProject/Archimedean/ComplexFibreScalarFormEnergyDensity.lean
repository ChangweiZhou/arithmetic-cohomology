module

public import RequestProject.Archimedean.ComplexFibreScalarFormEnergyCoefficient

/-! A genuine chart-invariant scalar-form energy density. The squared original
form coefficient and the actual area weight have the same Jacobian law. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set Filter
open ArithCoh.Curves
open scoped ContDiff Topology ComplexConjugate
namespace ArithCoh.Archimedean
variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))
local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarFormEnergyDensityTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ
variable (A : ComplexFibreSmoothAreaDensity C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf))

/-- Coherent smooth unit-line coefficients are produced from the genuine
area-normalized squared form coefficient, with no supplied scalar smoothness premise. -/
def complexFibreScalarFormEnergyUnitCore
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreSmoothLineZeroSubmodule C σ hSmooth O := by
  refine ⟨fun i z => complexFibreCanonicalUnitCoefficient C σ hSmooth i z.val *
    complexFibreScalarFormEnergyCoefficient C σ hSmooth A form i z.val, ?_⟩
  constructor
  · intro i
    refine ⟨fun z => complexFibreCanonicalUnitCoefficient C σ hSmooth i z *
      complexFibreScalarFormEnergyCoefficient C σ hSmooth A form i z, ?_, fun _ => rfl⟩
    exact (((complexFibreCanonicalUnitCoefficient_analyticOnNhd C σ hSmooth i).contDiffOn_of_completeSpace (n := ∞)).restrict_scalars ℝ).mul
      (complexFibreScalarFormEnergyCoefficient_smooth C σ hSmooth A form i)
  · intro i j z hz
    change complexFibreCanonicalUnitCoefficient C σ hSmooth i z *
      complexFibreScalarFormEnergyCoefficient C σ hSmooth A form i z = _
    rw [complexFibreScalarFormEnergyCoefficient_transition C σ hSmooth A form i j hz,
      complexFibreCanonicalUnitCoefficient_overlap C σ hSmooth i j z hz]
    exact mul_assoc _ _ _

/-- The form energy density is an actual original global smooth scalar. -/
def complexFibreScalarFormEnergyDensity
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreSmoothScalarSubmodule C σ hSmooth :=
  complexFibreUnitCoreToScalar C σ hSmooth
    (complexFibreScalarFormEnergyUnitCore C σ hSmooth A form)

/-- Its literal scalar value in every original frame chart is the actual
area-normalized squared norm of the original form coefficient. -/
theorem complexFibreScalarFormEnergyDensity_in_chart
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ)
    (hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target) :
    complexFibreScalarInChart C σ hSmooth
      (complexFibreScalarFormEnergyDensity C σ hSmooth A form).val i.center z =
      complexFibreScalarFormEnergyCoefficient C σ hSmooth A form i z := by
  have h := congrArg (fun s : complexFibreSmoothLineZeroSubmodule C σ hSmooth O =>
    s.val i ⟨z, hz⟩) (complexFibreUnitCoreToScalar_rightInverse C σ hSmooth
      (complexFibreScalarFormEnergyUnitCore C σ hSmooth A form))
  change complexFibreCanonicalUnitCoefficient C σ hSmooth i z *
      complexFibreScalarInChart C σ hSmooth
        (complexFibreScalarFormEnergyDensity C σ hSmooth A form).val i.center z =
    complexFibreCanonicalUnitCoefficient C σ hSmooth i z *
      complexFibreScalarFormEnergyCoefficient C σ hSmooth A form i z at h
  exact mul_left_cancel₀ (complexFibreCanonicalUnitCoefficient_ne_zero C σ hSmooth i z hz) h

/-- The global energy density is real and nonnegative at every actual point. -/
theorem complexFibreScalarFormEnergyDensity_nonneg
    (form : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (p : ComplexRationalPoint C σ) :
    0 ≤ ((complexFibreScalarFormEnergyDensity C σ hSmooth A form).val p).re := by
  let i := complexFibreCanonicalUnitFrameChart C σ p
  let φ := complexFibreLineFrameChart C σ hSmooth O i
  have hp : p ∈ φ.source := complexFibreLineFrameChart_mem_source C σ hSmooth O i
  have h := complexFibreScalarFormEnergyDensity_in_chart C σ hSmooth A form i
    (φ p) (φ.map_source hp)
  change (complexFibreScalarFormEnergyDensity C σ hSmooth A form).val (φ.symm (φ p)) = _ at h
  rw [φ.left_inv hp] at h
  rw [h]
  exact complexFibreScalarFormEnergyCoefficient_re_nonneg C σ hSmooth A form i _
    (φ.map_source hp)

end ArithCoh.Archimedean
