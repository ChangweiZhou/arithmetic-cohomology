module

public import RequestProject.Archimedean.ComplexFibreScalarUnitFormEquivalence
public import RequestProject.Archimedean.ComplexFibreCanonicalScalarPairing
public import RequestProject.Archimedean.ComplexFibreIntegratedFormCompletion

/-!
# The literal pairing on the original coherent smooth scalar (0,1)-forms

The scalar coefficients are the original tangent maps evaluated at `1` on
actual chart targets, and zero outside. Their pairing is the finite plane
integral sum of `partition * conj(coefficient) * coefficient`, with no area
factor and no line metric in its definition. Cancellation of the genuine
unit coefficients proves equality with the original unit-line form pairing.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory Set
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local instance complexFibreScalarFormPairingPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

/-- Restrict the original scalar form to a genuine frame-chart target and
read its literal anti-holomorphic coefficient by evaluating at `1`. -/
def complexFibreOriginalScalarFormCoefficient
    (ω : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target then
    ω.val i.center ⟨z, hz.1⟩ 1 else 0

/-- The established coefficient-preserving top-open equivalence makes the
actual scalar/unit form equivalence available to the integrated form model. -/
def complexFibreScalarOpenUnitFormCoreEquiv :
    complexFibreCoherentSmooth01Submodule C σ hSmooth ≃ₗ[ℂ]
      complexFibreOpenSmoothLineOneSubmodule C σ hSmooth O ⊤ :=
  (complexFibreScalarUnitFormCoreEquiv C σ hSmooth).trans
    (complexFibreOpenLineOneTopEquiv C σ hSmooth O).symm

theorem complexFibreOriginalFormCoefficient_scalar
    (ω : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : ComplexFibreLineFrameChartIndex C σ O) (z : ℂ) :
    complexFibreOriginalFormCoefficient C σ hSmooth O
      (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth ω) i z =
        complexFibreCanonicalUnitCoefficient C σ hSmooth i z *
          complexFibreOriginalScalarFormCoefficient C σ hSmooth ω i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i).target
  · rw [complexFibreOriginalFormCoefficient, dif_pos hz,
      complexFibreOriginalScalarFormCoefficient, dif_pos hz]
    rfl
  · simp only [complexFibreOriginalFormCoefficient, complexFibreOriginalScalarFormCoefficient,
      dif_neg hz, mul_zero]

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf))

/-- Literal scalar-form density. In degree one there is no area factor. -/
def complexFibreSupportedScalarFormPairingDensity
    (ω η : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : P.frames) (z : ℂ) : ℂ :=
  (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) *
    star (complexFibreOriginalScalarFormCoefficient C σ hSmooth ω i.val z) *
      complexFibreOriginalScalarFormCoefficient C σ hSmooth η i.val z

/-- The actual unit metric cancels the actual unit coefficients, including
the original outside-target zero convention. -/
theorem complexFibreSupportedFormPairingDensity_scalar
    (ω η : complexFibreCoherentSmooth01Submodule C σ hSmooth)
    (i : P.frames) (z : ℂ) :
    complexFibreSupportedFormPairingDensity C σ hSmooth O P
      (complexFibreCanonicalUnitMetric C σ hSmooth)
      (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth ω)
      (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth η) i z =
        complexFibreSupportedScalarFormPairingDensity C σ hSmooth P ω η i z := by
  classical
  by_cases hz : z ∈ (complexFibreLineFrameChart C σ hSmooth O i.val).target
  · unfold complexFibreSupportedFormPairingDensity complexFibreSupportedScalarFormPairingDensity
    rw [complexFibreOriginalFormCoefficient_scalar, complexFibreOriginalFormCoefficient_scalar]
    change (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) *
      (((complexFibreCanonicalUnitMetric C σ hSmooth).weight i.val z : ℂ) *
        star (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z *
          complexFibreOriginalScalarFormCoefficient C σ hSmooth ω i.val z) *
        (complexFibreCanonicalUnitCoefficient C σ hSmooth i.val z *
          complexFibreOriginalScalarFormCoefficient C σ hSmooth η i.val z)) = _
    rw [complexFibreCanonicalUnitMetric_scalar_pairing C σ hSmooth i.val z hz]
    exact (mul_assoc _ _ _).symm
  · simp only [complexFibreSupportedFormPairingDensity,
      complexFibreSupportedScalarFormPairingDensity, complexFibrePartitionChartWeight,
      if_neg hz, Complex.ofReal_zero, zero_mul]

theorem complexFibreSupportedScalarFormPairingDensity_integrable
    (ω η : complexFibreCoherentSmooth01Submodule C σ hSmooth) (i : P.frames) :
    Integrable (complexFibreSupportedScalarFormPairingDensity C σ hSmooth P ω η i) :=
  (complexFibreSupportedFormPairingDensity_integrable C σ hSmooth O P
    (complexFibreCanonicalUnitMetric C σ hSmooth)
    (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth ω)
    (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth η) i).congr
      (Filter.Eventually.of_forall
        (complexFibreSupportedFormPairingDensity_scalar C σ hSmooth P ω η i))

/-- The actual finite scalar-form integral, independently defined on the
original coherent smooth form carrier. -/
def complexFibreIntegratedScalarFormPairing
    (ω η : complexFibreCoherentSmooth01Submodule C σ hSmooth) : ℂ :=
  ∑ i : P.frames, ∫ z : ℂ,
    complexFibreSupportedScalarFormPairingDensity C σ hSmooth P ω η i z

theorem complexFibreIntegratedScalarFormPairing_eq_unitForm
    (ω η : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreIntegratedScalarFormPairing C σ hSmooth P ω η =
      complexFibreIntegratedFormPairing C σ hSmooth O P
        (complexFibreCanonicalUnitMetric C σ hSmooth)
        (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth ω)
        (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth η) := by
  unfold complexFibreIntegratedScalarFormPairing complexFibreIntegratedFormPairing
  apply Finset.sum_congr rfl
  intro i _
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun z =>
    (complexFibreSupportedFormPairingDensity_scalar C σ hSmooth P ω η i z).symm)

/-- The original scalar forms embedded in the established unit-line completion.
This comparison map is not the definition of the scalar pairing. -/
def complexFibreScalarFormToUnitL2 :
    complexFibreCoherentSmooth01Submodule C σ hSmooth →ₗ[ℂ]
      ComplexFibreFormL2 C σ hSmooth O P (complexFibreCanonicalUnitMetric C σ hSmooth) :=
  (complexFibreSmoothFormToL2 C σ hSmooth O P
    (complexFibreCanonicalUnitMetric C σ hSmooth)).comp
      (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth).toLinearMap

theorem complexFibreScalarFormToUnitL2_injective :
    Function.Injective (complexFibreScalarFormToUnitL2 C σ hSmooth P) :=
  (complexFibreSmoothFormToL2_injective C σ hSmooth O P
    (complexFibreCanonicalUnitMetric C σ hSmooth)).comp
      (complexFibreScalarOpenUnitFormCoreEquiv C σ hSmooth).injective

/-- Exact comparison with the existing form Hilbert inner product. -/
theorem complexFibreIntegratedScalarFormPairing_eq_unitInner
    (ω η : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    complexFibreIntegratedScalarFormPairing C σ hSmooth P ω η =
      ⟪complexFibreScalarFormToUnitL2 C σ hSmooth P ω,
        complexFibreScalarFormToUnitL2 C σ hSmooth P η⟫_ℂ := by
  rw [complexFibreIntegratedScalarFormPairing_eq_unitForm]
  exact (complexFibreSmoothFormToL2_inner C σ hSmooth O P
    (complexFibreCanonicalUnitMetric C σ hSmooth) _ _).symm

end ArithCoh.Archimedean
