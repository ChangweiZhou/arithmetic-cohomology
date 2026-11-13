module

public import RequestProject.Archimedean.ComplexFibreHolomorphicFormScalarConjugation
public import RequestProject.Archimedean.ComplexFibreScalarFormPartitionIndependence

/-!
# The intrinsic Hermitian pairing on actual holomorphic one-forms

The definition is the literal finite partition sum of plane integrals of
`partition * conj(omega_i) * psi_i` on the actual differential coefficients.
The actual scalar-form conjugation map proves integrability, positivity, and
partition independence. No pairing, measure, area, or metric comparison is
supplied as a hypothesis.

Conjugation reverses the two scalar-pairing arguments. With the usual
`dz wedge dbar(z) = -2 i dx wedge dy` orientation, the local integral is
`(i / 2) psi wedge conj(omega)`.

This file is a source-only candidate until its two new geometric adapters
and this owner have passed the serial checked dependency gate.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory
open ArithCoh.Curves
open scoped Topology InnerProductSpace ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

local notation "O" => SheafOfModules.unit C.X.ringCatSheaf
local notation "Forms" => ComplexFibreUnitCorrectedHolomorphicOneForms C σ hSmooth
local notation "J" => complexFibreHolomorphicOneFormConjugate C σ hSmooth

local instance intrinsicHolomorphicPairingPointTopology :
    TopologicalSpace (ComplexRationalPoint C σ) := complexRationalPointTopology C σ

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf))

/-- The actual differential coefficients and original partition weights. -/
def complexFibreSupportedHolomorphicOneFormPairingDensity
    (ω ψ : Forms) (i : P.frames) (z : ℂ) : ℂ :=
  (complexFibrePartitionChartWeight C σ hSmooth O P i z : ℂ) *
    conj (ω.val i.val z) * ψ.val i.val z

/-- Conjugating both forms reverses the scalar pairing arguments. -/
theorem complexFibreSupportedHolomorphicOneFormPairingDensity_eq_scalar
    (ω ψ : Forms) (i : P.frames) (z : ℂ) :
    complexFibreSupportedHolomorphicOneFormPairingDensity C σ hSmooth P ω ψ i z =
      complexFibreSupportedScalarFormPairingDensity C σ hSmooth P (J ψ) (J ω) i z := by
  unfold complexFibreSupportedHolomorphicOneFormPairingDensity
    complexFibreSupportedScalarFormPairingDensity
  rw [complexFibreHolomorphicOneFormConjugate_coefficient,
    complexFibreHolomorphicOneFormConjugate_coefficient]
  simp only [Complex.star_def, Complex.conj_conj]
  ring

theorem complexFibreSupportedHolomorphicOneFormPairingDensity_integrable
    (ω ψ : Forms) (i : P.frames) :
    Integrable (complexFibreSupportedHolomorphicOneFormPairingDensity C σ hSmooth P ω ψ i) :=
  (complexFibreSupportedScalarFormPairingDensity_integrable C σ hSmooth P (J ψ) (J ω) i).congr
    (Filter.Eventually.of_forall fun z =>
      (complexFibreSupportedHolomorphicOneFormPairingDensity_eq_scalar C σ hSmooth P ω ψ i z).symm)

/-- The intrinsic pairing is defined by the original differential integral,
before invoking any Hilbert comparison. -/
def complexFibreHolomorphicOneFormPairing (ω ψ : Forms) : ℂ :=
  ∑ i : P.frames, ∫ z : ℂ,
    complexFibreSupportedHolomorphicOneFormPairingDensity C σ hSmooth P ω ψ i z

theorem complexFibreHolomorphicOneFormPairing_eq_scalar (ω ψ : Forms) :
    complexFibreHolomorphicOneFormPairing C σ hSmooth P ω ψ =
      complexFibreIntegratedScalarFormPairing C σ hSmooth P (J ψ) (J ω) := by
  unfold complexFibreHolomorphicOneFormPairing complexFibreIntegratedScalarFormPairing
  apply Finset.sum_congr rfl
  intro i _
  exact integral_congr_ae (Filter.Eventually.of_forall
    (complexFibreSupportedHolomorphicOneFormPairingDensity_eq_scalar C σ hSmooth P ω ψ i))

/-- A proved comparison into the accepted unit-line Hilbert space. This
conjugate-linear map is not used to define the pairing. -/
def complexFibreHolomorphicOneFormToUnitL2 :
    Forms →ₗ⋆[ℂ]
      ComplexFibreFormL2 C σ hSmooth O P (complexFibreCanonicalUnitMetric C σ hSmooth) :=
  (complexFibreScalarFormToUnitL2 C σ hSmooth P).comp J

theorem complexFibreHolomorphicOneFormToUnitL2_injective :
    Function.Injective (complexFibreHolomorphicOneFormToUnitL2 C σ hSmooth P) :=
  (complexFibreScalarFormToUnitL2_injective C σ hSmooth P).comp
    (complexFibreHolomorphicOneFormConjugate_injective C σ hSmooth)

theorem complexFibreHolomorphicOneFormPairing_eq_unitInner (ω ψ : Forms) :
    complexFibreHolomorphicOneFormPairing C σ hSmooth P ω ψ =
      ⟪complexFibreHolomorphicOneFormToUnitL2 C σ hSmooth P ψ,
        complexFibreHolomorphicOneFormToUnitL2 C σ hSmooth P ω⟫_ℂ := by
  rw [complexFibreHolomorphicOneFormPairing_eq_scalar,
    complexFibreIntegratedScalarFormPairing_eq_unitInner]
  rfl

/-- The differential pairing is intrinsic: two actual subordinate
partitions give exactly the same complex number. -/
theorem complexFibreHolomorphicOneFormPairing_partition_independent
    (Q : ComplexFibreFiniteFramePartition C σ hSmooth O) (ω ψ : Forms) :
    complexFibreHolomorphicOneFormPairing C σ hSmooth P ω ψ =
      complexFibreHolomorphicOneFormPairing C σ hSmooth Q ω ψ := by
  rw [complexFibreHolomorphicOneFormPairing_eq_scalar,
    complexFibreHolomorphicOneFormPairing_eq_scalar]
  exact complexFibreIntegratedScalarFormPairing_partition_independent C σ hSmooth P Q (J ψ) (J ω)

theorem complexFibreHolomorphicOneFormPairing_nonneg (ω : Forms) :
    0 ≤ (complexFibreHolomorphicOneFormPairing C σ hSmooth P ω ω).re := by
  rw [complexFibreHolomorphicOneFormPairing_eq_scalar]
  exact complexFibreIntegratedScalarFormPairing_nonneg C σ hSmooth P (J ω)

theorem complexFibreHolomorphicOneFormPairing_eq_zero_iff (ω : Forms) :
    complexFibreHolomorphicOneFormPairing C σ hSmooth P ω ω = 0 ↔ ω = 0 := by
  rw [complexFibreHolomorphicOneFormPairing_eq_scalar,
    complexFibreIntegratedScalarFormPairing_eq_zero_iff]
  constructor
  · intro h
    apply complexFibreHolomorphicOneFormConjugate_injective C σ hSmooth
    simpa only [map_zero] using h
  · rintro rfl
    exact map_zero _

theorem complexFibreHolomorphicOneFormPairing_pos (ω : Forms) (hω : ω ≠ 0) :
    0 < (complexFibreHolomorphicOneFormPairing C σ hSmooth P ω ω).re := by
  rw [complexFibreHolomorphicOneFormPairing_eq_scalar]
  apply complexFibreIntegratedScalarFormPairing_pos C σ hSmooth P (J ω)
  intro h
  apply hω
  apply complexFibreHolomorphicOneFormConjugate_injective C σ hSmooth
  simpa only [map_zero] using h

/-- The actual differential integral satisfies all positive-definite
Hermitian axioms, without a base-point-freeness premise. -/
def complexFibreHolomorphicOneFormInnerProductCore : InnerProductSpace.Core ℂ Forms where
  inner := complexFibreHolomorphicOneFormPairing C σ hSmooth P
  conj_inner_symm ω ψ := by
    simp_rw [complexFibreHolomorphicOneFormPairing_eq_unitInner]
    exact inner_conj_symm _ _
  re_inner_nonneg ω := complexFibreHolomorphicOneFormPairing_nonneg C σ hSmooth P ω
  add_left ω ψ θ := by
    simp_rw [complexFibreHolomorphicOneFormPairing_eq_unitInner]
    rw [map_add, inner_add_right]
  smul_left ω ψ a := by
    simp_rw [complexFibreHolomorphicOneFormPairing_eq_unitInner]
    rw [map_smulₛₗ, inner_smul_right]
  definite ω hω := (complexFibreHolomorphicOneFormPairing_eq_zero_iff C σ hSmooth P ω).mp hω

/-- A type synonym records the partition used to install the normed
structure. The proved pairing independence identifies all such choices. -/
def ComplexFibreHolomorphicOneFormEnergySection
    (_P : ComplexFibreFiniteFramePartition C σ hSmooth O) : Type := Forms

instance complexFibreHolomorphicOneFormEnergySectionAddCommGroup :
    AddCommGroup (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P) :=
  inferInstanceAs (AddCommGroup Forms)

instance complexFibreHolomorphicOneFormEnergySectionModule :
    Module ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P) :=
  inferInstanceAs (Module ℂ Forms)

instance complexFibreHolomorphicOneFormEnergySectionNormedAddCommGroup :
    NormedAddCommGroup (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P) :=
  (complexFibreHolomorphicOneFormInnerProductCore C σ hSmooth P).toNormedAddCommGroup

instance complexFibreHolomorphicOneFormEnergySectionInnerProductSpace :
    InnerProductSpace ℂ (ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P) :=
  InnerProductSpace.ofCore { complexFibreHolomorphicOneFormInnerProductCore C σ hSmooth P with }

def complexFibreHolomorphicOneFormEnergySectionOfForms :
    Forms ≃ₗ[ℂ] ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P :=
  LinearEquiv.refl ℂ _

theorem complexFibreHolomorphicOneFormEnergySection_inner
    (ω ψ : ComplexFibreHolomorphicOneFormEnergySection C σ hSmooth P) :
    ⟪ω, ψ⟫_ℂ = complexFibreHolomorphicOneFormPairing C σ hSmooth P ω ψ := rfl

end ArithCoh.Archimedean
