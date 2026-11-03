module

public import RequestProject.Mumford.OriginalS6SemilinearTwoBasisTransitionCore

public import RequestProject.Mumford.OriginalS6SemilinearReferenceDeterminant
public import RequestProject.Mumford.FiniteNormSquareFrameTransitionScalar
public import RequestProject.SerreLambda.IntegralDeterminantLineMaps

/-!
# H12: semilinear determinant of TWO ACTUAL local bases in one S6 space

The G1.9 atlas defect is now controlled by two genuine scalar systems:
* c_geom over R_v, obtained by applying detCoordinate to the
  ACTUAL B_v/P_v/T_v exterior atlas change (H11);
* c_S6 over K, obtained from determinantScalar of the actual
  F_v-bases transported to the ORIGINAL S6 H0 generic spaces.

The missing calculation is NOT a Picard-class comparison.
Given a real field equivalence sigma:F~=K, a genuine F-linear
coefficient change u:V~=W, its K-linear version uK under
the transported scalar actions, and two actual K-linear
maps eV,eW to one unchanged original generic space Z
that make the square COMMUTE,

           V  --uK--> W
           |          |
          eV         eW
           v          v
           Z --id-->  Z,

we prove that the precise K-determinant transition of
the same two bases is sigma of the F-determinant transition:

 detScalar(b^K,c^K,id_Z) = sigma(detScalar(b,c,u)).

The source bases b,c are TRUE F-bases; b^K,c^K are obtained
only by native `Module.Basis.mapCoeffs sigma` followed by
the actual K-linear identifications eV,eW. This proof
uses `semilinearBasis_det` from the PREVIOUS G1.8 module
and `Module.Basis.det_map`; no determinant scalar is
given as a separate theorem input.

A second theorem specializes the field determinant transition
of actual localized R_v bases to the native R_v scalar
using the already-proved `basis_det_scalarExtension`.
This is the exact F_v→K piece necessary to identify
c_geom with the fixed-S6 scalar.

Still separate is producing the commuting original-S6
H0 identification for arbitrary independent omega atlases
and matching the original Fin-index reindexing sign.
No claim of full atlas independence or global DRR here.

SOURCE ONLY — uncompiled Lean candidate, no Lake/CI/axiom audit.
-/

