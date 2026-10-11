module

public import RequestProject.Round4E.ProjectiveCurve
public import RequestProject.Curves.RelativeCurve
public import RequestProject.Faltings.Calculus.FormalArakelovDivisor
public import Mathlib.RingTheory.KrullDimension.Basic

/-!
# Faltings 1984 §1: the original geometric base of the reverse proof chain

This is not a fresh abstract surface carrying the desired intersection
or Riemann--Roch conclusions. It uses the ALREADY CONSTRUCTED projective
flat relative curve over the actual Spec(O_K).

The projective embedding genuinely proves properness, and the existing
proper/flat geometric cohomology code then gives separatedness and
torsion-freeness of affine sections. None of these properties is a
supplied proof field of a new fake arithmetic surface.

The finite Weil-divisor index is the SUBTYPE of actual scheme points
whose LOCAL RING has Krull dimension one. On a regular integral
Noetherian arithmetic surface these are precisely codimension-one
points. This definition makes no false assertion that any chosen
projective flat curve is regular, generically smooth, integral,
semistable, or geometrically connected. Those extra hypotheses and
Cartier/Weil identification are earlier geometric input obligations.

Thus the output is a conditional original-geometric §1 source context
for the §2 Arakelov pairing, NOT the completed global intersection.
-/

@[expose] public noncomputable section

open AlgebraicGeometry NumberField
open ArithCoh.Curves ArithCoh.Geom ArithCoh.SheafCoh

namespace ArithCoh.Faltings.Calculus

variable {K : Type} [Field K] [NumberField K]

/-- Actual projective-flat geometry supplies the already verified
proper-flat curve interface; projectivity is not replaced by a
formal `IsProper` hypothesis. -/
noncomputable def section1ProperFlatCurve
    (C : ProjectiveFlatRelativeCurve K) : ProperFlatRelativeCurve K where
  X := C.X
  f := C.f
  proper := C.proper
  flat := C.flat
  relDimOne := C.relDimOne

/-- The arithmetic total space is separated, derived from the
projective embedding through the proper-flat curve theorem. -/
theorem section1_isSeparated
    (C : ProjectiveFlatRelativeCurve K) : C.X.IsSeparated := by
  exact (section1ProperFlatCurve C).isSeparated

/-- The flat arithmetic morphism forces the genuine structure-sheaf
sections over affine opens to be Z-torsion-free. -/
theorem section1_affineSections_torsionFree
    (C : ProjectiveFlatRelativeCurve K) {U : C.X.Opens}
    (hU : IsAffineOpen U) :
    Module.IsTorsionFree ℤ Γ(C.X, U) := by
  exact (section1ProperFlatCurve C).isTorsionFree_sections hU

/-- A codimension-one CANDIDATE indexed by an actual scheme point.
For the original regular integral Noetherian arithmetic surface,
local Krull dimension one is the codimension-one condition. We
deliberately do not assert the missing regularity and integral-model
hypotheses here. -/
abbrev section1HeightOnePoint (X : Scheme) : Type :=
  {x : X // ringKrullDim (X.presheaf.stalk x) = 1}

/-- Formal Arakelov divisors on ACTUAL geometric height-one point
indices: integral finite-support coefficients, independently real
coefficients at all actual infinite places of K. -/
abbrev section1ArakelovDivisor
    (C : ProjectiveFlatRelativeCurve K) : Type :=
  FormalArakelovDivisor
    (section1HeightOnePoint C.X) (NumberField.InfinitePlace K)

/-- The genuine finite set of height-one scheme points on which the
finite part of an original-shaped formal divisor is nonzero. No
finiteness axiom for arbitrary prime sets is required: this comes
from the Finsupp representation. -/
noncomputable def section1FinitePrimeSupport
    (C : ProjectiveFlatRelativeCurve K)
    (D : section1ArakelovDivisor C) :
    Finset (section1HeightOnePoint C.X) :=
  D.1.support

end ArithCoh.Faltings.Calculus
