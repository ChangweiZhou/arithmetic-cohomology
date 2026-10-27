module

public import RequestProject.Jorgenson.ForwardSpinAssociatedDependentVectorBundle
public import RequestProject.Jorgenson.ForwardSpinAssociatedTopologicalLine
public import RequestProject.Jorgenson.ForwardSpinAssociatedSectionL2Norm
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.FiberBundle.Basic

/-!
# Jorgenson J09d2c5 — actual CONTINUOUS dependent spin-line sections

The previous source constructs the actual ORIGINAL complex
sign-line dependent Mathlib FiberBundle/VectorBundle from
the physical x/y/diagonal two-sheet cover, not a generic
bundle with arbitrary holonomy.

The original geometric sign quotient E_sign previously
supported CONTINUOUS associated sections. The dependent
total-space homeomorphism gives a literal one-to-one
correspondence between:

  s_assoc : C(B, E_sign),  π ∘ s_assoc = id_B;
  s_dep   : C(B, Bundle.TotalSpace ℂ E), proj ∘ s_dep = id_B,

where B is the ORIGINAL ℂ/(ℤ+τℤ) complex torus and
E_y is its genuine associated one-dimensional fibre.

This is a concrete continuous section equivalence.
It is NOT merely a set-level choice of Fourier coefficients
nor a separate abstract Hilbert-space isomorphism.
The actual associated fibre Hermitian norm is pointwise
unchanged by the homeomorphism, and its BASE squared
norm is continuous. Therefore the old original
Haar/Euclidean L² norm identities apply without
an AEMeasurable premise to all these genuine
continuous dependent spin sections.

A holomorphic section structure, C¹/C² Sobolev core,
closed spin dbar, adjoint and Quillen frame remain
separate mathematical producers.

NO Lean/Lake compilation, tests, CI or branch changes.
Uncompiled proof candidates only.
-/

@[expose] public noncomputable section

open Bundle MeasureTheory

namespace ArithCoh.Jorgenson.ForwardFlatTorus

/-- TRUE continuous dependent section of the ORIGINAL
geometric associated complex sign line, with its actual
Mathlib global FiberBundle and the original base
projection (not an arbitrary continuous map). -/
structure OriginalSpinDependentContinuousSection
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) where
  toFun :
    C(OriginalSpinGeometricBase a b hb,
      OriginalSpinDependentTotal c a b hb)
  over : ∀ y, Bundle.TotalSpace.proj (toFun y) = y

/-- Every original continuous associated-quotient section
is a true continuous dependent vector-bundle section via
the independently constructed genuine homeomorphism. -/
noncomputable def originalSpinDependentSectionOfAssociated
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (s : OriginalSpinContinuousAssociatedSection c a b hb) :
    OriginalSpinDependentContinuousSection c a b hb where
  toFun :=
    ⟨fun y => (originalSpinDependentTotalHomeomorph c a b hb).symm
        (s.toFun y),
      (originalSpinDependentTotalHomeomorph c a b hb).symm.continuous.comp
        s.toFun.continuous⟩
  over y := by
    have h := originalSpinDependentTotal_projection c a b hb
      ((originalSpinDependentTotalHomeomorph c a b hb).symm (s.toFun y))
    rw [(originalSpinDependentTotalHomeomorph c a b hb).apply_symm_apply] at h
    exact h.symm.trans (s.over y)

/-- Conversely, any original dependent continuous spin-line
section gives an honest continuous section in the
original physical deck-sign quotient total space. -/
noncomputable def originalSpinAssociatedSectionOfDependent
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (s : OriginalSpinDependentContinuousSection c a b hb) :
    OriginalSpinContinuousAssociatedSection c a b hb where
  toFun :=
    ⟨fun y => (originalSpinDependentTotalHomeomorph c a b hb)
        (s.toFun y),
      (originalSpinDependentTotalHomeomorph c a b hb).continuous.comp
        s.toFun.continuous⟩
  over y :=
    (originalSpinDependentTotal_projection c a b hb (s.toFun y)).trans (s.over y)

/-- The TWO actual geometric continuous-section translations
are inverse. Neither direction chooses a global continuous
physical covering lift; both use the independently constructed
original sign quotient/dependent total HOMEOMORPHISM. -/
noncomputable def originalSpinContinuousSectionsEquiv
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    OriginalSpinDependentContinuousSection c a b hb ≃
      OriginalSpinContinuousAssociatedSection c a b hb where
  toFun := originalSpinAssociatedSectionOfDependent c a b hb
  invFun := originalSpinDependentSectionOfAssociated c a b hb
  left_inv := by
    intro s
    cases s with
    | mk f hf =>
        unfold originalSpinAssociatedSectionOfDependent
          originalSpinDependentSectionOfAssociated
        congr 1
        apply ContinuousMap.ext
        intro y
        exact (originalSpinDependentTotalHomeomorph c a b hb).symm_apply_apply (f y)
  right_inv := by
    intro s
    cases s with
    | mk f hf =>
        unfold originalSpinAssociatedSectionOfDependent
          originalSpinDependentSectionOfAssociated
        congr 1

/-- The fibrewise Hermitian metric of the ACTUAL sign-associated
spin bundle descends to the dependent Mathlib total space,
without introducing any independently prescribed Quillen norm. -/
def originalSpinDependentFibreNorm
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (p : OriginalSpinDependentTotal c a b hb) : ℝ :=
  originalSpinAssociatedFibreNorm c a b hb
    (originalSpinDependentTotalHomeomorph c a b hb p)

/-- This original Hermitian fibre norm on the dependent total
is genuinely CONTINUOUS, by composition of the already
independently proved sign quotient norm and global homeomorphism. -/
theorem originalSpinDependentFibreNorm_continuous
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    Continuous (originalSpinDependentFibreNorm c a b hb) :=
  (originalSpinAssociatedFibreNorm_continuous c a b hb).comp
    (originalSpinDependentTotalHomeomorph c a b hb).continuous

/-- Pointwise compatibility of the independently constructed
original physical sign quotient metric with the true
dependent spin-bundle Hermitian metric. -/
theorem originalSpinDependentSection_normSq_eq_associated
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (s : OriginalSpinDependentContinuousSection c a b hb)
    (y : OriginalSpinGeometricBase a b hb) :
    ENNReal.ofReal
      ((originalSpinDependentFibreNorm c a b hb (s.toFun y))^2) =
    originalSpinAssociatedSectionNormSq c a b hb
      ⟨(originalSpinAssociatedSectionOfDependent c a b hb s).toFun,
        (originalSpinAssociatedSectionOfDependent c a b hb s).over⟩ y :=
  rfl

/-- The true original dependent complex spin-line section
squared Hermitian norm is CONTINUOUS on the original
elliptic base; its measurability for geometric L² now
requires no extra assumptions. -/
theorem originalSpinDependentSection_normSq_continuous
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b)
    (s : OriginalSpinDependentContinuousSection c a b hb) :
    Continuous (fun y : OriginalSpinGeometricBase a b hb =>
      ENNReal.ofReal
        ((originalSpinDependentFibreNorm c a b hb (s.toFun y))^2)) := by
  exact ENNReal.continuous_ofReal.comp
    (((originalSpinDependentFibreNorm_continuous c a b hb).comp
      s.toFun.continuous).pow 2)

end ArithCoh.Jorgenson.ForwardFlatTorus
