module

public import RequestProject.Mumford.OriginalOmegaDivisorGaugePullback
public import RequestProject.Mumford.OriginalS6CanonicalDivisorNormInput

/-!
# Original S6 finite Cartier divisor: SAME omega atlas with reversed frames

This is an original-geometry instantiation of the preceding gauge,
square and pullback identities, with *no new geometric objects*:

* `C` is the project's original lci arithmetic curve,
* `E` is the original finite-flat effective Cartier divisor,
* `a.A` and `a.B` are the two ACTUAL omega frames in its previously
  constructed finite common atlas,
* `swapOriginalOmegaFrames` uses the same opens and original sheaf,
  merely reversing those two genuine omega trivializations.

Consequently the literal original S6 quotient determinant lattices
Q1 and Q2 do not change. The square of the PULLED-BACK omega gauge
is exactly the frame change on the actual `omega²|E` cocycle, and
multiplication of two genuine finite-divisor CHART SECTION coordinates
has precisely that scalar, not an arbitrary unit.

This is a concrete same-cover component of the original norm
multiplication square. Passing from one original affine cover to
another, proving the *full* B-linear multiplication diagram,
the global exterior determinant descent and Mumford-13 are still
not supplied. No source is claimed kernel-verified without a build.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.DRR.Divisor ArithCoh.DRR.MumfordCanonicalDivisor
open ArithCoh.Mumford.OriginalFrameSquare

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (E : RelEffCartierDivisor C.f)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

/-- The same original omega cover with the two actual frames exchanged.
It has exactly the old affine opens, cover and finite-index evidence. -/
noncomputable def swapOriginalOmegaFrames :
    AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf where
  ι := a.ι
  fintype := a.fintype
  U := a.U
  affine := a.affine
  cover := a.cover
  A := a.B
  B := a.A

/-- The original geometric omega gauge restricted to the ACTUAL divisor,
not to a formal generic finite algebra. -/
noncomputable def originalOmegaDivisorGauge (i : a.ι) :
    Γ(E.D, originalDivisorOpens C E a i) :=
  pullbackFrameGauge E.ι a.U a.A a.B i

/-- At every point of the original finite divisor the true frame
change is a unit. Its inverse is the reverse original frame map,
even over potentially singular fibres. -/
theorem originalOmegaDivisorGauge_isUnit (i : a.ι) :
    IsUnit (originalOmegaDivisorGauge C E a i) :=
  pullbackFrameGauge_isUnit E.ι a.U a.A a.B i

/-- The original omega-squared cocycles on the two true presentations
are related by precisely the SQUARE of the original omega gauge.
It is an equality of the original divisor's transition functions. -/
theorem originalOmegaDivisor_squaredCocycle (i j : a.ι) :
    (originalOmegaSquaredCocycle C E a).transition i j *
      (resO inf_le_right (originalOmegaDivisorGauge C E a j)) ^ 2 =
    (resO inf_le_left (originalOmegaDivisorGauge C E a i)) ^ 2 *
      (originalOmegaSquaredCocycle
        C E (swapOriginalOmegaFrames C a)).transition i j := by
  rw [originalOmegaChartProduct_transitions C E a i j,
    originalOmegaChartProduct_transitions C E
      (swapOriginalOmegaFrames C a) i j]
  exact pullbackFrameGauge_squared_cocycle E.ι a.U a.A a.B i j

/-- A complete PAIR of actual original omega|E chart-section tuples,
viewed through the two genuine frame families on the SAME pulled-back
cover, has the expected product coefficient `u_i²`. -/
theorem originalOmegaDivisor_chartSectionProduct (i : a.ι)
    (s t : ChartSec (originalDivisorOpens C E a)
      (originalOmegaCocycle C E (swapOriginalOmegaFrames C a)) ⊤) :
    (resO inf_le_right (originalOmegaDivisorGauge C E a i) * s.1 i) *
      (resO inf_le_right (originalOmegaDivisorGauge C E a i) * t.1 i) =
    (resO inf_le_right (originalOmegaDivisorGauge C E a i)) ^ 2 *
      (s.1 i * t.1 i) := by
  exact pullbackFrameGauge_section_product E.ι a.U a.A a.B i
    (⊤ ⊓ originalDivisorOpens C E a i) inf_le_right (s.1 i) (t.1 i)

/-- Both true finite-divisor omega quotient determinant data, before
and after the original omega frame exchange, retain the LITERAL
original nonacyclic S6 Q1 lattice. -/
theorem originalOmegaS6Quotient_swap :
    (originalOmegaQuotientChartData C E a).lattice =
      (originalOmegaQuotientChartData C E
        (swapOriginalOmegaFrames C a)).lattice := by
  simp only [originalOmegaQuotientChartData_lattice]

/-- The same original Cartier divisor's omega-squared quotient
preserves exactly the nonacyclic S6 Q2 determinant lattice;
no independent tensor norm comparison is postulated. -/
theorem originalOmegaSquaredS6Quotient_swap :
    (originalOmegaSquaredQuotientChartData C E a).lattice =
      (originalOmegaSquaredQuotientChartData C E
        (swapOriginalOmegaFrames C a)).lattice := by
  simp only [originalOmegaSquaredQuotientChartData_lattice]

end ArithCoh.Mumford.OriginalS6Divisor
