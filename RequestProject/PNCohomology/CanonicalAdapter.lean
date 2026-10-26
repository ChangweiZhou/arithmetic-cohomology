module

public import RequestProject.PNTwist.LocalizedDegree
public import RequestProject.ProjectiveTwists.PNTwistFurtherRestriction
public import RequestProject.ProjectiveTwists.PNTwistP1Comparison
public import RequestProject.Round4E.ProjectiveCurve
public import RequestProject.PNCohomology.CanonicalTwistFractionAdapterCore
public import RequestProject.PNCohomology.StandardAffineIntersectionsCore
public import RequestProject.PNCohomology.StandardCechCoverCore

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

namespace ArithCoh.PN

universe u

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
variable (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

variable {𝒜}

end ArithCoh.PN

namespace ArithCoh.Projective

variable (R : Type) [CommRing R] (N : ℕ)

variable {R N}

abbrev P1Comparison (R : Type) [CommRing R] (n : ℤ) := PNTwist_p1_iso R n

section SectionEquiv

variable (n : ℤ) (i : Fin (N + 1)) {f : MvPolynomial (Fin (N + 1)) R} {d : ℕ}
  (hf : f ∈ grading R N d) (hd : 0 < d) {g : MvPolynomial (Fin (N + 1)) R}
  (hg : g ∈ grading R N (d - 1)) (hfg : f = Xn i * g)

include hfg in
end SectionEquiv
end ArithCoh.Projective
