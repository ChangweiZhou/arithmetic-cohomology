module

public import RequestProject.Archimedean.ComplexFibreLineOneL2Pairing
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

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical
open scoped ComplexConjugate

namespace ArithCoh.Archimedean

variable {K : Type} [Field K] [NumberField K]
  (C : ProjectiveFlatRelativeCurve K) (σ : K →+* ℂ)
  (hSmooth : SmoothOfRelativeDimension 1 (genericFibreMap C)) (L : C.X.Modules)

/-- The actual smooth line-valued descent one-forms, with the L² choices recorded in
the type so that their metric topology is independent of existing instances. -/
def ComplexFibreLineOneL2PreHilbert
    (_P : ComplexFibreFiniteFramePartition C σ hSmooth L)
    (_H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L) : Type :=
  complexFibreSmoothLineOneSubmodule C σ hSmooth L

variable (P : ComplexFibreFiniteFramePartition C σ hSmooth L)
  (H : ComplexFibreSmoothLineCoefficientMetric C σ hSmooth L)

instance complexFibreLineOneL2PreHilbert_addCommGroup :
    AddCommGroup (ComplexFibreLineOneL2PreHilbert C σ hSmooth L P H) :=
  inferInstanceAs (AddCommGroup (complexFibreSmoothLineOneSubmodule C σ hSmooth L))

instance complexFibreLineOneL2PreHilbert_module :
    Module ℂ (ComplexFibreLineOneL2PreHilbert C σ hSmooth L P H) :=
  inferInstanceAs (Module ℂ (complexFibreSmoothLineOneSubmodule C σ hSmooth L))

theorem complexFibreLineOneL2Pairing_zero_right
    (f : complexFibreSmoothLineOneSubmodule C σ hSmooth L) :
    complexFibreLineOneL2Pairing C σ hSmooth L P H f 0 = 0 := by
  simpa only [zero_smul, zero_mul] using
    complexFibreLineOneL2Pairing_smul_right C σ hSmooth L P H f f 0

/-- The inner product core uses the actual integrated pairing. -/
def complexFibreLineOneL2InnerProductCore :
    InnerProductSpace.Core ℂ (ComplexFibreLineOneL2PreHilbert C σ hSmooth L P H) where
  inner := complexFibreLineOneL2Pairing C σ hSmooth L P H
  conj_inner_symm x y := complexFibreLineOneL2Pairing_conj_symm C σ hSmooth L P H y x
  re_inner_nonneg x := by
    by_cases hx : x = 0
    · subst x
      rw [complexFibreLineOneL2Pairing_zero_right]
      exact le_rfl
    · exact (complexFibreLineOneL2Pairing_pos C σ hSmooth L P H x hx).le
  add_left x y z := by
    rw [← complexFibreLineOneL2Pairing_conj_symm C σ hSmooth L P H z (x + y),
      complexFibreLineOneL2Pairing_add_right, map_add,
      complexFibreLineOneL2Pairing_conj_symm, complexFibreLineOneL2Pairing_conj_symm]
  smul_left x y a := by
    rw [← complexFibreLineOneL2Pairing_conj_symm C σ hSmooth L P H y (a • x),
      complexFibreLineOneL2Pairing_smul_right, map_mul,
      complexFibreLineOneL2Pairing_conj_symm]
  definite x hx := by
    by_contra hne
    have hp := complexFibreLineOneL2Pairing_pos C σ hSmooth L P H x hne
    rw [hx] at hp
    exact (lt_irrefl 0) hp

instance complexFibreLineOneL2PreHilbert_normedAddCommGroup :
    NormedAddCommGroup (ComplexFibreLineOneL2PreHilbert C σ hSmooth L P H) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ _ _ _ _
    (complexFibreLineOneL2InnerProductCore C σ hSmooth L P H)

instance complexFibreLineOneL2PreHilbert_innerProductSpace :
    InnerProductSpace ℂ (ComplexFibreLineOneL2PreHilbert C σ hSmooth L P H) :=
  InnerProductSpace.ofCore _

/-- Reinterpretation preserves exactly the original smooth descent section. -/
def complexFibreLineOneL2OfSmooth :
    complexFibreSmoothLineOneSubmodule C σ hSmooth L ≃ₗ[ℂ]
      ComplexFibreLineOneL2PreHilbert C σ hSmooth L P H :=
  LinearEquiv.refl ℂ _

theorem complexFibreLineOneL2OfSmooth_inner
    (f g : complexFibreSmoothLineOneSubmodule C σ hSmooth L) :
    inner ℂ (complexFibreLineOneL2OfSmooth C σ hSmooth L P H f)
      (complexFibreLineOneL2OfSmooth C σ hSmooth L P H g) =
      complexFibreLineOneL2Pairing C σ hSmooth L P H f g := rfl

/-- Degree-one L² Hilbert space of the actual line descent sections. -/
abbrev ComplexFibreLineOneL2Hilbert :=
  UniformSpace.Completion (ComplexFibreLineOneL2PreHilbert C σ hSmooth L P H)

theorem complexFibreLineOneL2Hilbert_completeSpace :
    CompleteSpace (ComplexFibreLineOneL2Hilbert C σ hSmooth L P H) := inferInstance

/-- The genuine smooth-one-form inner product extends to the completion. -/
def complexFibreLineOneL2ToHilbert :
    ComplexFibreLineOneL2PreHilbert C σ hSmooth L P H →ₗᵢ[ℂ]
      ComplexFibreLineOneL2Hilbert C σ hSmooth L P H :=
  UniformSpace.Completion.toComplₗᵢ

theorem complexFibreLineOneL2ToHilbert_denseRange :
    DenseRange (complexFibreLineOneL2ToHilbert C σ hSmooth L P H) :=
  UniformSpace.Completion.denseRange_coe

theorem complexFibreLineOneL2ToHilbert_inner
    (f g : ComplexFibreLineOneL2PreHilbert C σ hSmooth L P H) :
    inner ℂ (complexFibreLineOneL2ToHilbert C σ hSmooth L P H f)
      (complexFibreLineOneL2ToHilbert C σ hSmooth L P H g) =
      complexFibreLineOneL2Pairing C σ hSmooth L P H f g :=
  UniformSpace.Completion.inner_coe f g

/-- The already constructed geometric choices give this Hilbert space without
additional analytic assumptions. -/
abbrev ComplexFibreConstructedLineOneL2Hilbert (hL : LocallyRankOne L) :=
  ComplexFibreLineOneL2Hilbert C σ hSmooth L
    (complexFibreFiniteFramePartition C σ hSmooth L hL)
    (complexFibreSmoothLineCoefficientMetric C σ hSmooth L hL)

end ArithCoh.Archimedean
