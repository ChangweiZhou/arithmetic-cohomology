module

public import RequestProject.Mumford.OriginalS6ExteriorFrameScalarCore

public import RequestProject.Mumford.OriginalS6SemilinearTwoBasisTransition
public import RequestProject.Mumford.FiniteNormSquareFrameTransitionScalar
public import RequestProject.Mumford.FiniteExteriorBaseChange

/-!
# H12: exact equality of an exterior frame transition and basis determinant

The prior H11 Cartier norm square uses the genuine scalar
  frameTransitionScalar(detCoordinate b, detCoordinate c,
                        exteriorMapEquiv n u)
of an actual R-linear map between top exterior powers of two
finite free coefficient modules. The original S6 K-reference
comparison uses `determinantScalar` of the same coefficient
basis change, transported through F_v ~= K.

This module identifies the FIRST pair without assumptions:

 frameTransitionScalar(detCoordinate b,detCoordinate c,
                       exteriorMapEquiv n u)
    = determinantScalar b c u.

It is proved on the ACTUAL wedge `detVector b` using the
native `exteriorMapEquiv_detVector` and
`detCoordinate_wedge`, not an abstract rank-one
Picard line or norm isomorphism.

The second theorem transports that exact scalar through a
genuine scalar extension R→F, then through a REAL FIELD
equivalence sigma:F~=K:
  sigma(frame scalar over F)
    = algebraMap R K (frame scalar over R).
The only arithmetic hypothesis is the normalization
sigma(algebraMap R F r)=algebraMap R K r, which is already
proved by the original height-one algebra-field equivalence.

Combining with `semilinearTwoBasisTransition` gives the
precise G1.9/H12 basis-scalar bridge whenever the ACTUAL
two original H0 generic comparison maps are coherent.

Remaining original-specific work: establish that coherence
for native `originalOmegaH0ToLocalAlgebraSections` and its
squared analogue and track `localReferenceReindex` signs.

No Lean compilation/Lake/CI. SOURCE CANDIDATES ONLY.
-/

