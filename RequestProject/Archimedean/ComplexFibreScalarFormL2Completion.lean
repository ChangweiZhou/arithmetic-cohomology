module

public import RequestProject.Archimedean.ComplexFibreScalarFormPairing
public import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# Hilbert completion of the original coherent smooth scalar (0,1)-forms

The pre-Hilbert carrier is the existing coherent smooth scalar form submodule,
with the partition choice recorded in its type. Its inner product is the
independently defined scalar chart integral. Positivity and definiteness follow
from the proved comparison with actual unit-line forms. Completion is an honest
Hilbert completion of that scalar form core, not an intrinsic cotangent-bundle
Lp space. No area density enters the degree-one pairing or this completion.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField MeasureTheory UniformSpace
open ArithCoh.Curves
open scoped Topology InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C))

/-- The original coherent smooth scalar forms with their scalar integral norm
recorded by the choice of finite partition. -/
def ComplexFibreScalarFormEnergySection
    (_P : ComplexFibreFiniteFramePartition C σ hSmooth
      (SheafOfModules.unit C.X.ringCatSheaf)) : Type :=
  complexFibreCoherentSmooth01Submodule C σ hSmooth

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth
  (SheafOfModules.unit C.X.ringCatSheaf))

instance complexFibreScalarFormEnergySectionAddCommGroup :
    AddCommGroup (ComplexFibreScalarFormEnergySection C σ hSmooth P) :=
  inferInstanceAs (AddCommGroup (complexFibreCoherentSmooth01Submodule C σ hSmooth))

instance complexFibreScalarFormEnergySectionModule :
    Module ℂ (ComplexFibreScalarFormEnergySection C σ hSmooth P) :=
  inferInstanceAs (Module ℂ (complexFibreCoherentSmooth01Submodule C σ hSmooth))

/-- This core's inner field is the literal independently defined scalar
integral; the unit-line comparison is used only to prove its axioms. -/
def complexFibreScalarFormEnergySectionCore :
    InnerProductSpace.Core ℂ (ComplexFibreScalarFormEnergySection C σ hSmooth P) where
  inner := complexFibreIntegratedScalarFormPairing C σ hSmooth P
  conj_inner_symm ω η := by
    simp_rw [complexFibreIntegratedScalarFormPairing_eq_unitInner]
    exact inner_conj_symm _ _
  re_inner_nonneg ω := by
    rw [complexFibreIntegratedScalarFormPairing_eq_unitInner]
    exact inner_self_nonneg
  add_left ω η θ := by
    simp_rw [complexFibreIntegratedScalarFormPairing_eq_unitInner]
    rw [map_add, inner_add_left]
  smul_left ω η a := by
    simp_rw [complexFibreIntegratedScalarFormPairing_eq_unitInner]
    rw [map_smul, inner_smul_left]
  definite ω hω := by
    have hj : complexFibreScalarFormToUnitL2 C σ hSmooth P ω = 0 :=
      inner_self_eq_zero.mp (by
        rw [← complexFibreIntegratedScalarFormPairing_eq_unitInner]
        exact hω)
    apply complexFibreScalarFormToUnitL2_injective C σ hSmooth P
    simpa only [map_zero] using hj

instance complexFibreScalarFormEnergySectionNormedAddCommGroup :
    NormedAddCommGroup (ComplexFibreScalarFormEnergySection C σ hSmooth P) :=
  (complexFibreScalarFormEnergySectionCore C σ hSmooth P).toNormedAddCommGroup

instance complexFibreScalarFormEnergySectionInnerProductSpace :
    InnerProductSpace ℂ (ComplexFibreScalarFormEnergySection C σ hSmooth P) :=
  InnerProductSpace.ofCore { complexFibreScalarFormEnergySectionCore C σ hSmooth P with }

/-- Reinterpretation preserves every original scalar form value. -/
def complexFibreScalarFormEnergySectionOfSmooth :
    complexFibreCoherentSmooth01Submodule C σ hSmooth ≃ₗ[ℂ]
      ComplexFibreScalarFormEnergySection C σ hSmooth P :=
  LinearEquiv.refl ℂ _

theorem complexFibreScalarFormEnergySection_inner
    (ω η : ComplexFibreScalarFormEnergySection C σ hSmooth P) :
    ⟪ω, η⟫_ℂ = complexFibreIntegratedScalarFormPairing C σ hSmooth P ω η := rfl

/-- Hilbert completion of the original coherent smooth scalar form carrier. -/
abbrev ComplexFibreScalarFormL2 :=
  Completion (ComplexFibreScalarFormEnergySection C σ hSmooth P)

def complexFibreScalarFormL2Embedding :
    ComplexFibreScalarFormEnergySection C σ hSmooth P →ₗᵢ[ℂ]
      ComplexFibreScalarFormL2 C σ hSmooth P :=
  Completion.toComplₗᵢ

theorem complexFibreScalarFormL2Embedding_denseRange :
    DenseRange (complexFibreScalarFormL2Embedding C σ hSmooth P) :=
  Completion.denseRange_coe

/-- The literal original coherent smooth scalar forms embedded in their own
Hilbert completion. -/
def complexFibreSmoothScalarFormToL2 :
    complexFibreCoherentSmooth01Submodule C σ hSmooth →ₗ[ℂ]
      ComplexFibreScalarFormL2 C σ hSmooth P :=
  (complexFibreScalarFormL2Embedding C σ hSmooth P).toLinearMap.comp
    (complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P).toLinearMap

theorem complexFibreSmoothScalarFormToL2_injective :
    Function.Injective (complexFibreSmoothScalarFormToL2 C σ hSmooth P) :=
  (complexFibreScalarFormL2Embedding C σ hSmooth P).injective.comp
    (complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P).injective

theorem complexFibreSmoothScalarFormToL2_denseRange :
    DenseRange (complexFibreSmoothScalarFormToL2 C σ hSmooth P) := by
  have hr : Set.range (complexFibreSmoothScalarFormToL2 C σ hSmooth P) =
      Set.range (complexFibreScalarFormL2Embedding C σ hSmooth P) := by
    ext x
    constructor
    · rintro ⟨ω, rfl⟩
      exact ⟨complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P ω, rfl⟩
    · rintro ⟨ω, rfl⟩
      obtain ⟨η, rfl⟩ := (complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P).surjective ω
      exact ⟨η, rfl⟩
  change Dense (Set.range (complexFibreSmoothScalarFormToL2 C σ hSmooth P))
  rw [hr]
  exact complexFibreScalarFormL2Embedding_denseRange C σ hSmooth P

theorem complexFibreSmoothScalarFormToL2_inner
    (ω η : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    ⟪complexFibreSmoothScalarFormToL2 C σ hSmooth P ω,
      complexFibreSmoothScalarFormToL2 C σ hSmooth P η⟫_ℂ =
      complexFibreIntegratedScalarFormPairing C σ hSmooth P ω η :=
  Completion.inner_coe
    (complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P ω)
    (complexFibreScalarFormEnergySectionOfSmooth C σ hSmooth P η)

/-- The independently defined scalar form norm is exactly the genuine
unit-line form norm, as a theorem about the established smooth embeddings. -/
theorem complexFibreScalarFormToUnitL2_norm
    (ω : complexFibreCoherentSmooth01Submodule C σ hSmooth) :
    ‖complexFibreScalarFormToUnitL2 C σ hSmooth P ω‖ =
      ‖complexFibreSmoothScalarFormToL2 C σ hSmooth P ω‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ),
    complexFibreSmoothScalarFormToL2_inner,
    ← complexFibreIntegratedScalarFormPairing_eq_unitInner]

end ArithCoh.Archimedean
