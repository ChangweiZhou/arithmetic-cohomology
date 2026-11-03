module

public import RequestProject.Mumford.OriginalOmegaFrameSquareCoherence

/-!
# Original omega finite-divisor norm: actual same-cover frame coherence

The original `AffineCommonFrames` contains two independently constructed
trivializations `a.A` and `a.B` of the ORIGINAL dualizing sheaf omega on
the SAME finite affine cover `a.U`. This is the precise local geometric
situation in which the global norm multiplication comparison must be
insensitive to the frame used for omega.

The first theorem shows that changing these two real frames on a single
chart is multiplication by a UNIT: its inverse is the reverse frame
change, derived from the original section-coordinate equivalences.
The next theorems instantiate the general geometric frame-square lemma
for these exact two original omega frame families. They prove the
multiplicative transition and the local section-product coefficient,
including the exponent TWO, with no arbitrary normalizing constant.

Crucially, this is not a formal Picard equality: the scalar and
its inverse come from the actual original module-sheaf frame maps
`(a.A i).e` and `(a.B i).e`. The true omega² cocycles are the
products of those same omega frame cocycles.

Still required: transport to the finite Cartier divisor by
`pullbackCocycle`, identification with the original S6 quotient
determinants, gluing across *different* affine covers, local-to-global
exterior norm descent and Mumford-13. No compilation was performed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open ArithCoh.Curves ArithCoh.RelativeCanonical ArithCoh.Geom
open ArithCoh.DRR.Divisor
open ArithCoh.Mumford.OriginalFrameSquare

namespace ArithCoh.Mumford.OriginalS6Divisor

variable {K : Type} [Field K] [NumberField K]
  (C : LCIProjectiveFlatRelativeCurve K)
  (a : AffineCommonFrames (omegaLine C).sheaf (omegaLine C).sheaf)

/-- The local frame-gauge coefficients are genuine UNITS:
the opposite frame comparison provides their inverse. -/
theorem originalOmega_frameGauge_mul_reverse (i : a.ι) :
    frameGauge a.U a.A a.B i *
      frameGauge a.U a.B a.A i = 1 := by
  let W : C.X.Opens := a.U i
  let z : Γ((omegaLine C).sheaf, W) :=
    ((a.A i).e W le_rfl).symm 1
  have hz : (a.A i).e W le_rfl z = 1 :=
    LinearEquiv.apply_symm_apply _ _
  have hBA : (a.B i).e W le_rfl z =
      frameGauge a.U a.B a.A i := by
    calc
      (a.B i).e W le_rfl z =
        lineTransition (a.B i) (a.A i) W le_rfl le_rfl *
          (a.A i).e W le_rfl z :=
        lineTransition_apply (a.B i) (a.A i) W le_rfl le_rfl z
      _ = frameGauge a.U a.B a.A i := by
        rw [hz, mul_one]
        rfl
  have h := lineTransition_apply (a.A i) (a.B i)
    W le_rfl le_rfl z
  rw [hz, hBA] at h
  exact h.symm

/-- The exact original omega frame cocycles differ by the FORCED
gauge of their two literal local sheaf frames, not by arbitrary units. -/
theorem originalOmega_frameGauge_transition (i j : a.ι) :
    (lineFrameCocycle a.U a.A).transition i j *
      resO inf_le_right (frameGauge a.U a.A a.B j) =
    resO inf_le_left (frameGauge a.U a.A a.B i) *
      (lineFrameCocycle a.U a.B).transition i j :=
  frameGauge_cocycle a.U a.A a.B i j

/-- The true tensor-square transition on the same original omega
cover has exactly the SQUARE of the original frame gauge. -/
theorem originalOmega_squaredFrame_transition (i j : a.ι) :
    (productChartCocycle (lineFrameCocycle a.U a.A)
      (lineFrameCocycle a.U a.A)).transition i j *
        (resO inf_le_right (frameGauge a.U a.A a.B j)) ^ 2 =
    (resO inf_le_left (frameGauge a.U a.A a.B i)) ^ 2 *
      (productChartCocycle (lineFrameCocycle a.U a.B)
        (lineFrameCocycle a.U a.B)).transition i j :=
  frameGauge_square_cocycle a.U a.A a.B i j

/-- At every actual original omega chart, the product of coordinates
of two genuine omega sections transforms by the square of the SAME
unit frame gauge as the genuine omega-squared transition cocycle. -/
theorem originalOmega_sectionProduct_transition (i : a.ι)
    (s t : Γ((omegaLine C).sheaf, a.U i)) :
    (a.A i).e (a.U i) le_rfl s *
      (a.A i).e (a.U i) le_rfl t =
    (frameGauge a.U a.A a.B i) ^ 2 *
      ((a.B i).e (a.U i) le_rfl s *
        (a.B i).e (a.U i) le_rfl t) :=
  frameGauge_section_product a.U a.A a.B i s t

end ArithCoh.Mumford.OriginalS6Divisor
