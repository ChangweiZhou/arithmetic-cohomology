module

public import RequestProject.Jorgenson.Surface.AtlasPort.LineOneL2Pairing
public import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# The actual degree-one line L² Hilbert space

The smooth line-valued one-forms carry the genuine integrated Hermitian pairing
constructed in `ComplexFibreLineOneL2Pairing`. A type alias records its finite chart
partition and coefficient metric without changing the topology of any existing
section type. The Hilbert space is the ordinary completion of this inner product
space, with the original smooth one-forms embedded densely and isometrically.
This degree-one L² space is not cohomological H¹ or a harmonic form space.
No finite-dimensionality, Hodge theorem, Quillen metric, or independence of
the chart and area choices is asserted here.
-/

@[expose] public noncomputable section

open CategoryTheory

open scoped ComplexConjugate

namespace ArithCoh.Archimedean.AtlasPort

variable {𝔐 : Type} [TopologicalSpace 𝔐] [CompactSpace 𝔐] [T2Space 𝔐] (𝔛 : LineAtlas 𝔐)

set_option linter.unusedSectionVars false

/-- The actual smooth line-valued descent one-forms, with the L² choices recorded in
the type so that their metric topology is independent of existing instances. -/
def ComplexFibreLineOneL2PreHilbert
    (_P : ComplexFibreFiniteFramePartition 𝔛)
    (_H : ComplexFibreSmoothLineCoefficientMetric 𝔛) : Type :=
  complexFibreSmoothLineOneSubmodule 𝔛

variable (P : ComplexFibreFiniteFramePartition 𝔛)
  (H : ComplexFibreSmoothLineCoefficientMetric 𝔛)

instance complexFibreLineOneL2PreHilbert_addCommGroup :
    AddCommGroup (ComplexFibreLineOneL2PreHilbert 𝔛 P H) :=
  inferInstanceAs (AddCommGroup (complexFibreSmoothLineOneSubmodule 𝔛))

instance complexFibreLineOneL2PreHilbert_module :
    Module ℂ (ComplexFibreLineOneL2PreHilbert 𝔛 P H) :=
  inferInstanceAs (Module ℂ (complexFibreSmoothLineOneSubmodule 𝔛))

theorem complexFibreLineOneL2Pairing_zero_right
    (f : complexFibreSmoothLineOneSubmodule 𝔛) :
    complexFibreLineOneL2Pairing 𝔛 P H f 0 = 0 := by
  simpa only [zero_smul, zero_mul] using
    complexFibreLineOneL2Pairing_smul_right 𝔛 P H f f 0

/-- The inner product core uses the actual integrated pairing. -/
def complexFibreLineOneL2InnerProductCore :
    InnerProductSpace.Core ℂ (ComplexFibreLineOneL2PreHilbert 𝔛 P H) where
  inner := complexFibreLineOneL2Pairing 𝔛 P H
  conj_inner_symm x y := complexFibreLineOneL2Pairing_conj_symm 𝔛 P H y x
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · subst x
      rw [complexFibreLineOneL2Pairing_zero_right]
      exact le_rfl
    · exact (complexFibreLineOneL2Pairing_pos 𝔛 P H x hx).le
  add_left x y z := by
    rw [← complexFibreLineOneL2Pairing_conj_symm 𝔛 P H z (x + y),
      complexFibreLineOneL2Pairing_add_right, map_add,
      complexFibreLineOneL2Pairing_conj_symm, complexFibreLineOneL2Pairing_conj_symm]
  smul_left x y a := by
    rw [← complexFibreLineOneL2Pairing_conj_symm 𝔛 P H y (a • x),
      complexFibreLineOneL2Pairing_smul_right, map_mul,
      complexFibreLineOneL2Pairing_conj_symm]
  definite x hx := by
    by_contra hne
    have hp := complexFibreLineOneL2Pairing_pos 𝔛 P H x hne
    rw [hx] at hp
    exact (lt_irrefl 0) hp

instance complexFibreLineOneL2PreHilbert_normedAddCommGroup :
    NormedAddCommGroup (ComplexFibreLineOneL2PreHilbert 𝔛 P H) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _
    (complexFibreLineOneL2InnerProductCore 𝔛 P H)

instance complexFibreLineOneL2PreHilbert_innerProductSpace :
    InnerProductSpace ℂ (ComplexFibreLineOneL2PreHilbert 𝔛 P H) :=
  InnerProductSpace.ofCore _

/-- Reinterpretation preserves exactly the original smooth descent section. -/
def complexFibreLineOneL2OfSmooth :
    complexFibreSmoothLineOneSubmodule 𝔛 ≃ₗ[ℂ]
      ComplexFibreLineOneL2PreHilbert 𝔛 P H :=
  LinearEquiv.refl ℂ _

theorem complexFibreLineOneL2OfSmooth_inner
    (f g : complexFibreSmoothLineOneSubmodule 𝔛) :
    inner ℂ (complexFibreLineOneL2OfSmooth 𝔛 P H f)
      (complexFibreLineOneL2OfSmooth 𝔛 P H g) =
      complexFibreLineOneL2Pairing 𝔛 P H f g := rfl

/-- Degree-one L² Hilbert space of the actual line descent sections. -/
abbrev ComplexFibreLineOneL2Hilbert :=
  UniformSpace.Completion (ComplexFibreLineOneL2PreHilbert 𝔛 P H)

theorem complexFibreLineOneL2Hilbert_completeSpace :
    CompleteSpace (ComplexFibreLineOneL2Hilbert 𝔛 P H) := inferInstance

/-- The genuine smooth-one-form inner product extends to the completion. -/
def complexFibreLineOneL2ToHilbert :
    ComplexFibreLineOneL2PreHilbert 𝔛 P H →ₗᵢ[ℂ]
      ComplexFibreLineOneL2Hilbert 𝔛 P H :=
  UniformSpace.Completion.toComplₗᵢ

theorem complexFibreLineOneL2ToHilbert_denseRange :
    DenseRange (complexFibreLineOneL2ToHilbert 𝔛 P H) :=
  UniformSpace.Completion.denseRange_coe

theorem complexFibreLineOneL2ToHilbert_inner
    (f g : ComplexFibreLineOneL2PreHilbert 𝔛 P H) :
    inner ℂ (complexFibreLineOneL2ToHilbert 𝔛 P H f)
      (complexFibreLineOneL2ToHilbert 𝔛 P H g) =
      complexFibreLineOneL2Pairing 𝔛 P H f g :=
  UniformSpace.Completion.inner_coe f g

end ArithCoh.Archimedean.AtlasPort