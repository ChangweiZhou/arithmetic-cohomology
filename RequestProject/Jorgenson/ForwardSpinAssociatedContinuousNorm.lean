module

public import RequestProject.Jorgenson.ForwardSpinCoverPhysicalCoveringAtlas
public import RequestProject.Jorgenson.ForwardSpinAssociatedSectionL2Norm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Maps.Basic
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Tactic.FunProp

/-!
# ORIGINAL associated spin line: remove the L2 measurability premise for continuous sections

Previous original-object code constructed the actual geometric
sign-associated line and a set-level equivalence between its sections
and odd functions on the original PHYSICAL complex-period cover.
Its normalized and physical-area L2-norm identities were conditional
on AEMeasurability of the BASE squared fibre norm.

This file closes that analytic regularity condition for EVERY
genuinely CONTINUOUS physical deck-odd function — without assuming
a continuous associated-bundle atlas or a desired integral equality.

The mathematical mechanism is exact:
  g(y) = ||s_f(y)||^2
  (g ∘ P)(x) = ||f(x)||^2                  [actual associated sign norm],
  P : X_cover -> X_base is a QUOTIENT MAP [proved from compact/T2
      original geometric periods, with exact two-element kernel],
  f is continuous on ACTUAL physical complex quotient.

Hence g∘P is continuous, so g itself is continuous by the quotient
topology universal property. In particular g is Borel measurable,
so the old physical-base integral equality now has NO
measurability hypothesis for a genuine continuous odd f.

This is stronger than invoking the covering atlas to assert
measurability. It is derived from the physical quotient geometry,
and it does not claim smooth or holomorphic bundle sections.

Uncompiled Lean source candidates. No Lean/Lake/CI/new branch.
-/

@[expose] public noncomputable section

open MeasureTheory Topology
open scoped ENNReal

namespace ArithCoh.Jorgenson.ForwardFlatTorus

local instance spinContinuousNormPhysicalMeasurable
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinPhysicalCover c a b hb) :=
  borel _

local instance spinContinuousNormBaseMeasurable
    (a b : ℝ) (hb : 0 < b) :
    MeasurableSpace (OriginalSpinGeometricBase a b hb) :=
  borel _

local instance spinContinuousNormBaseBorel
    (a b : ℝ) (hb : 0 < b) :
    BorelSpace (OriginalSpinGeometricBase a b hb) :=
  ⟨rfl⟩

/-- Genuine CONTINUOUS equivariant functions on the original
physical x/y/diagonal complex-period covering quotient.
The deck-odd law is checked pointwise, not represented by
abstract Fourier parity. -/
structure OriginalSpinContinuousOdd
    (c : SpinDoubleCoverKind) (a b : ℝ) (hb : 0 < b) where
  toFun : C(OriginalSpinPhysicalCover c a b hb, ℂ)
  deck_odd : ∀ x,
    toFun (x+originalCoverPhysicalDeckPoint c a b hb) = -toFun x

/-- Forgetting continuity produces precisely the genuine old
sign-equivariant functions on the ORIGINAL physical covering
quotient; no spin/Fourier line replacement is used. -/
def OriginalSpinContinuousOdd.toOdd
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (f : OriginalSpinContinuousOdd c a b hb) :
    originalSpinOddFunctions c a b hb :=
  ⟨fun x => f.toFun x, f.deck_odd⟩

/-- True associated geometric sign-line section obtained from
a continuous deck-odd function. The section still has set-level
codomain until its bundle atlas is provided. -/
noncomputable def OriginalSpinContinuousOdd.associatedSection
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (f : OriginalSpinContinuousOdd c a b hb) :
    OriginalSpinAssociatedSection c a b hb :=
  originalSpinAssociatedSectionOfOdd c a b hb f.toOdd

/-- The genuine associated Hermitian square norm pulls back
to the ordinary continuous squared complex norm of the
original physical-cover function, at EVERY actual covering
point, not just almost everywhere. -/
theorem OriginalSpinContinuousOdd.associatedNormSq_pullback
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (f : OriginalSpinContinuousOdd c a b hb)
    (x : OriginalSpinPhysicalCover c a b hb) :
    originalSpinAssociatedSectionNormSq c a b hb f.associatedSection
      (originalCoverPhysicalToBaseHom c a b hb x) =
        ENNReal.ofReal (‖f.toFun x‖^2) :=
  originalSpinAssociatedSectionNormSq_pullback c a b hb f.toOdd x

/-- MAIN: the square norm of an associated section obtained
from an actually CONTINUOUS physical deck-odd function is
CONTINUOUS ON THE ORIGINAL BASE torus.
This uses the quotient-map universal property and the
previous original cover/line fibre-norm comparison, NOT
a postulated continuous bundle trivialization. -/
theorem OriginalSpinContinuousOdd.associatedNormSq_continuous
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (f : OriginalSpinContinuousOdd c a b hb) :
    Continuous
      (originalSpinAssociatedSectionNormSq c a b hb f.associatedSection) := by
  have hquot := originalCoverPhysicalToBase_isQuotientMap c a b hb
  apply hquot.continuous_iff.mpr
  have heq :
      (originalSpinAssociatedSectionNormSq c a b hb
        f.associatedSection) ∘
        originalCoverPhysicalToBaseHom c a b hb =
        fun x : OriginalSpinPhysicalCover c a b hb =>
          ENNReal.ofReal (‖f.toFun x‖^2) := by
    funext x
    exact f.associatedNormSq_pullback x
  rw [heq]
  exact ENNReal.continuous_ofReal.comp
    ((continuous_norm.comp f.toFun.continuous).pow 2)

/-- The BASE associated fibre norm is hence AEMeasurable for
every genuine continuous odd physical-cover function. This
DISCHARGES the exact regularity premise from the previous
spin-line L2 integration theorem. -/
theorem OriginalSpinContinuousOdd.associatedNormSq_aemeasurable
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (f : OriginalSpinContinuousOdd c a b hb) :
    AEMeasurable
      (originalSpinAssociatedSectionNormSq c a b hb f.associatedSection)
      (flatComplexQuotientArea a b hb.ne') :=
  f.associatedNormSq_continuous.measurable.aemeasurable

/-- ORIGINAL normalized Euclidean-area L2 squared norm transfer,
now with NO extraneous measurability hypothesis for continuous
equivariant functions and their ACTUAL associated sign-line
sections. -/
theorem OriginalSpinContinuousOdd.associatedL2_normalized
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (f : OriginalSpinContinuousOdd c a b hb) :
    (∫⁻ y,
      originalSpinAssociatedSectionNormSq c a b hb f.associatedSection y
      ∂flatComplexQuotientArea a b hb.ne') =
      (∫⁻ x, ENNReal.ofReal (‖f.toFun x‖^2)
        ∂originalCoverPhysicalQuotientArea c a b hb) :=
  originalSpinAssociatedSection_L2_normalized
    c a b hb f.toOdd f.associatedNormSq_aemeasurable

/-- ORIGINAL PHYSICAL unnormalized Euclidean area L2 identity,
with its true geometric factor TWO, now unconditional for
continuous deck-equivariant physical-cover functions. -/
theorem OriginalSpinContinuousOdd.associatedL2_physical_factor_two
    {c : SpinDoubleCoverKind} {a b : ℝ} {hb : 0 < b}
    (f : OriginalSpinContinuousOdd c a b hb) :
    (∫⁻ x, ENNReal.ofReal (‖f.toFun x‖^2)
        ∂originalCoverPhysicalEuclideanArea c a b hb) =
      (2 : ℝ≥0∞) *
        (∫⁻ y,
          originalSpinAssociatedSectionNormSq c a b hb
            f.associatedSection y
          ∂originalSpinBaseEuclideanArea a b hb) :=
  originalSpinAssociatedSection_L2_physical_factor_two
    c a b hb f.toOdd f.associatedNormSq_aemeasurable

end ArithCoh.Jorgenson.ForwardFlatTorus
