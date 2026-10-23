module

public import RequestProject.PNTwist.LocalizedDegree
public import RequestProject.PNCohomology.CanonicalTwistFractionAdapterCore
public import RequestProject.ProjectiveTwists.PNTwistFurtherRestriction
public import RequestProject.ProjectiveTwists.PNTwistP1Comparison
public import RequestProject.Round4E.ProjectiveCurve

/-!
# Aristotle cohomology API on the canonical projective twisting sheaf

Compatibility names for the archived F2 proof chain. There is only one projective
space, twisting sheaf, coordinate frame, and scalar action: the existing canonical
objects. The archived homogeneous-fraction presentation is related to the canonical
section presentation by equality of values in the actual localization.

The generic fraction API and generic `secToLoc` proofs originate in supplied
Aristotle archive (9); canonical section transport and its comparison are integrated
here. No cohomology or finiteness claim is assumed by this adapter.
-/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory Opposite MvPolynomial HomogeneousLocalization
  ArithCoh.Geom ArithCoh.PN ArithCoh.ProjectiveTwists

namespace ArithCoh.Projective
abbrev P1Comparison (R : Type) [CommRing R] (n : ℤ) := PNTwist_p1_iso R n

end ArithCoh.Projective
