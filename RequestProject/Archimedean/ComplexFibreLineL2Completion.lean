module

public import RequestProject.Archimedean.ComplexFibreIntegratedLinePairing
public import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# The actual integrated L2 Hilbert completion

The metric and partition choices are recorded in the type carrying the
integrated norm. The smooth descent space embeds isometrically and densely in
its Hilbert completion; the squared norm is the actual integrated energy.
No completed global dbar operator or Hodge decomposition is asserted here.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory NumberField TopologicalSpace Set MeasureTheory UniformSpace
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped InnerProductSpace

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

local instance lineL2CompletionPointTopology : TopologicalSpace (ComplexRationalPoint C σ) :=
  complexRationalPointTopology C σ

def ComplexFibreLineEnergySection
    (_P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (_A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
    (_H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) : Type :=
  complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (A : ComplexFibreSmoothAreaDensity C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

instance complexFibreLineEnergySectionAddCommGroup :
    AddCommGroup (ComplexFibreLineEnergySection C σ hSmooth L P A H) :=
  inferInstanceAs (AddCommGroup (complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤))

instance complexFibreLineEnergySectionModule :
    Module ℂ (ComplexFibreLineEnergySection C σ hSmooth L P A H) :=
  inferInstanceAs (Module ℂ (complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤))

def complexFibreLineEnergySectionEquiv :
    ComplexFibreLineEnergySection C σ hSmooth L P A H ≃ₗ[ℂ]
      complexFibreOpenSmoothLineZeroSubmodule C σ hSmooth L ⊤ :=
  LinearEquiv.refl ℂ _

def complexFibreLineEnergySectionCore :
    InnerProductSpace.Core ℂ (ComplexFibreLineEnergySection C σ hSmooth L P A H) :=
  complexFibreIntegratedLineInnerProductCore C σ hSmooth L P A H

instance complexFibreLineEnergySectionNormedAddCommGroup :
    NormedAddCommGroup (ComplexFibreLineEnergySection C σ hSmooth L P A H) :=
  (complexFibreLineEnergySectionCore C σ hSmooth L P A H).toNormedAddCommGroup

instance complexFibreLineEnergySectionInnerProductSpace :
    InnerProductSpace ℂ (ComplexFibreLineEnergySection C σ hSmooth L P A H) :=
  InnerProductSpace.ofCore
    { complexFibreLineEnergySectionCore C σ hSmooth L P A H with }

theorem complexFibreLineEnergySection_inner
    (f g : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    ⟪f, g⟫_ℂ = complexFibreIntegratedLinePairing C σ hSmooth L P A H
      (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)
      (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H g) := rfl

theorem complexFibreLineEnergySection_norm_sq
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    ‖f‖ ^ 2 = complexFibreIntegratedScalarEnergy C σ hSmooth L P A H
      (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f) := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), complexFibreLineEnergySection_inner,
    complexFibreIntegratedLinePairing_self]
  rfl

abbrev ComplexFibreLineL2 :=
  Completion (ComplexFibreLineEnergySection C σ hSmooth L P A H)

def complexFibreLineL2Embedding :
    ComplexFibreLineEnergySection C σ hSmooth L P A H →ₗᵢ[ℂ]
      ComplexFibreLineL2 C σ hSmooth L P A H :=
  Completion.toComplₗᵢ (𝕜 := ℂ)
    (E := ComplexFibreLineEnergySection C σ hSmooth L P A H)

theorem complexFibreLineL2Embedding_injective :
    Function.Injective (complexFibreLineL2Embedding C σ hSmooth L P A H) :=
  (complexFibreLineL2Embedding C σ hSmooth L P A H).injective

theorem complexFibreLineL2Embedding_denseRange :
    DenseRange (complexFibreLineL2Embedding C σ hSmooth L P A H) :=
  Completion.denseRange_coe

theorem complexFibreLineL2Embedding_norm_sq
    (f : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    ‖complexFibreLineL2Embedding C σ hSmooth L P A H f‖ ^ 2 =
      complexFibreIntegratedScalarEnergy C σ hSmooth L P A H
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f) := by
  rw [(complexFibreLineL2Embedding C σ hSmooth L P A H).norm_map,
    complexFibreLineEnergySection_norm_sq]

theorem complexFibreLineL2Embedding_inner
    (f g : ComplexFibreLineEnergySection C σ hSmooth L P A H) :
    ⟪complexFibreLineL2Embedding C σ hSmooth L P A H f,
      complexFibreLineL2Embedding C σ hSmooth L P A H g⟫_ℂ =
      complexFibreIntegratedLinePairing C σ hSmooth L P A H
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H f)
        (complexFibreLineEnergySectionEquiv C σ hSmooth L P A H g) := by
  exact (Completion.inner_coe f g).trans
    (complexFibreLineEnergySection_inner C σ hSmooth L P A H f g)

def complexFibreLineL2CompleteSpace : CompleteSpace (ComplexFibreLineL2 C σ hSmooth L P A H) :=
  inferInstance

def complexFibreLineL2InnerProductSpace :
    InnerProductSpace ℂ (ComplexFibreLineL2 C σ hSmooth L P A H) := inferInstance

end ArithCoh.Archimedean
