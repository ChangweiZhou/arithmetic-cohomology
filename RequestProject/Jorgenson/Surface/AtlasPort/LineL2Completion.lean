module

public import RequestProject.Jorgenson.Surface.AtlasPort.IntegratedLinePairing
public import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# The actual integrated L2 Hilbert completion

The metric and partition choices are recorded in the type carrying the
integrated norm. The smooth descent space embeds isometrically and densely in
its Hilbert completion; the squared norm is the actual integrated energy.
No completed global dbar operator or Hodge decomposition is asserted here.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Set MeasureTheory UniformSpace

open scoped InnerProductSpace

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false


def ComplexFibreLineEnergySection
    (_P : ComplexFibreFiniteFramePartition 𝔛)
    (_A : ComplexFibreSmoothAreaDensity 𝔛)
    (_H : ComplexFibreSmoothLineCoefficientMetric 𝔛) : Type :=
  complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤

variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (A : ComplexFibreSmoothAreaDensity 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

instance complexFibreLineEnergySectionAddCommGroup :
    AddCommGroup (ComplexFibreLineEnergySection 𝔛 P A H) :=
  inferInstanceAs (AddCommGroup (complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤))

instance complexFibreLineEnergySectionModule :
    Module ℂ (ComplexFibreLineEnergySection 𝔛 P A H) :=
  inferInstanceAs (Module ℂ (complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤))

def complexFibreLineEnergySectionEquiv :
    ComplexFibreLineEnergySection 𝔛 P A H ≃ₗ[ℂ]
      complexFibreOpenSmoothLineZeroSubmodule 𝔛 ⊤ :=
  LinearEquiv.refl ℂ _

def complexFibreLineEnergySectionCore :
    InnerProductSpace.Core ℂ (ComplexFibreLineEnergySection 𝔛 P A H) :=
  complexFibreIntegratedLineInnerProductCore 𝔛 P A H

instance complexFibreLineEnergySectionNormedAddCommGroup :
    NormedAddCommGroup (ComplexFibreLineEnergySection 𝔛 P A H) :=
  (complexFibreLineEnergySectionCore 𝔛 P A H).toNormedAddCommGroup

instance complexFibreLineEnergySectionInnerProductSpace :
    InnerProductSpace ℂ (ComplexFibreLineEnergySection 𝔛 P A H) :=
  InnerProductSpace.ofCore
    { complexFibreLineEnergySectionCore 𝔛 P A H with }

theorem complexFibreLineEnergySection_inner
    (f g : ComplexFibreLineEnergySection 𝔛 P A H) :
    ⟪f, g⟫_ℂ = complexFibreIntegratedLinePairing 𝔛 P A H
      (complexFibreLineEnergySectionEquiv 𝔛 P A H f)
      (complexFibreLineEnergySectionEquiv 𝔛 P A H g) := rfl

theorem complexFibreLineEnergySection_norm_sq
    (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    ‖f‖ ^ 2 = complexFibreIntegratedScalarEnergy 𝔛 P A H
      (complexFibreLineEnergySectionEquiv 𝔛 P A H f) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), complexFibreLineEnergySection_inner,
    complexFibreIntegratedLinePairing_self]
  rfl

abbrev ComplexFibreLineL2 :=
  Completion (ComplexFibreLineEnergySection 𝔛 P A H)

def complexFibreLineL2Embedding :
    ComplexFibreLineEnergySection 𝔛 P A H →ₗᵢ[ℂ]
      ComplexFibreLineL2 𝔛 P A H :=
  Completion.toComplₗᵢ (𝕜 := ℂ)
    (E := ComplexFibreLineEnergySection 𝔛 P A H)

theorem complexFibreLineL2Embedding_injective :
    Function.Injective (complexFibreLineL2Embedding 𝔛 P A H) :=
  (complexFibreLineL2Embedding 𝔛 P A H).injective

theorem complexFibreLineL2Embedding_denseRange :
    DenseRange (complexFibreLineL2Embedding 𝔛 P A H) :=
  Completion.denseRange_coe

theorem complexFibreLineL2Embedding_norm_sq
    (f : ComplexFibreLineEnergySection 𝔛 P A H) :
    ‖complexFibreLineL2Embedding 𝔛 P A H f‖ ^ 2 =
      complexFibreIntegratedScalarEnergy 𝔛 P A H
        (complexFibreLineEnergySectionEquiv 𝔛 P A H f) := by
  rw [(complexFibreLineL2Embedding 𝔛 P A H).norm_map,
    complexFibreLineEnergySection_norm_sq]

theorem complexFibreLineL2Embedding_inner
    (f g : ComplexFibreLineEnergySection 𝔛 P A H) :
    ⟪complexFibreLineL2Embedding 𝔛 P A H f,
      complexFibreLineL2Embedding 𝔛 P A H g⟫_ℂ =
      complexFibreIntegratedLinePairing 𝔛 P A H
        (complexFibreLineEnergySectionEquiv 𝔛 P A H f)
        (complexFibreLineEnergySectionEquiv 𝔛 P A H g) := by
  exact (Completion.inner_coe f g).trans
    (complexFibreLineEnergySection_inner 𝔛 P A H f g)

def complexFibreLineL2CompleteSpace : CompleteSpace (ComplexFibreLineL2 𝔛 P A H) :=
  inferInstance

def complexFibreLineL2InnerProductSpace :
    InnerProductSpace ℂ (ComplexFibreLineL2 𝔛 P A H) := inferInstance

end ArithCoh.Archimedean.AtlasPort