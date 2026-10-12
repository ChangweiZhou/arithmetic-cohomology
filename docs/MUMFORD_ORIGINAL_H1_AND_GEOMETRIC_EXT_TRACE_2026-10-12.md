# DRR/Mumford: original derived H1 and geometric top-Ext trace

**October 12, 2026 — seventh source-only iteration.**
Existing branch `codex/mumford-branch`; no branch created.
No Lean or Lake compilation, GitHub Actions run, or executed
`#print axioms` in this iteration. Every new declaration here is
a SOURCE CANDIDATE, not a kernel-verified theorem.

## A. The original H1 comparison is the native derived-functor map

New producer
`RequestProject/SerreLambda/CommonCechH1Naturality.lean`.

The original S4 smart Cech complex is literally C^0 -> Z^1,
with H1 its FULL cokernel. The map on its cocycles is obtained
from the original coefficient sheaf map, rather than from a
newly chosen basis or an independently supplied cohomology map.

The key identity on each original Yoneda 1-cocycle is

    baseCechClass(phi(c)) = H'map(phi)(baseCechClass(c)),

specializing the existing genuine Yoneda-class naturality
`CechRes.cechClass_map`. Quotient surjectivity then proves the
commuting square on the entire H1 cokernel, without deleting
torsion. Composing with the existing
`arithmeticCurve_sheafH_linearEquiv_naturality` gives the
specific missing declaration:

    commonCechTruncationH1_naturality.

This is a named equality with the NATIVE
`TwistGeneration.cohomologyLinearMap (baseHom C.f) phi 1`.

The existing Ext target source
`ArithmeticOriginalTopExtCohomology.lean` gains

    arithmeticOriginalTopExtSerreSheafH1Equiv_eq_originalMap,

which identifies the original top-Ext H1 equivalence with the
actual derived sheaf-cohomology map for that SAME original
global sheaf comparison.

New `ArithmeticOriginalTopExtDerivedH1Naturality.lean`
proves full native derived H1 naturality for every original
locally invertible coefficient sheaf morphism `L -> L'`;
the previous source established only the Cech quotient square.

**Boundary:** none of these is an analytic H1 comparison,
a Grothendieck intrinsic trace, or a Quillen normalization.

## B. Actual original S6 geometric trace on the new Ext target model

New source
`RequestProject/SerreLambda/ArithmeticOriginalTopExtGeometricTrace.lean`.

Use the ORIGINAL S4 finite-projective models:

- P of the given original coefficient L;
- Q of the original S6 target `omegaAdj ⊗ L^-1`;
- T of the actual top-Yoneda-Ext target
  `originalTopExtAdjunction ⊗ L^-1`.

The independently existing original S6 geometric roof
constructs `arithmeticSerreGeometricModelInverse`
from `dualD P.d` to `Q.d`. The already constructed
original coefficient sheaf comparison supplies the actual
original S4 `commonCechTruncationMap Q -> T`.
The repo-native `modelComparisonAlong` lifts that map
to `Q.d -> T.d`, with its genuine augmentation homotopy.

The new endpoint
`arithmeticOriginalTopExtGeometricModelInverse`
is the COMPOSITE `dualD P.d -> Q.d -> T.d`.
Its quasi-isomorphism is derived from the original S6
geometric trace and the original target sheaf map.
The forward geometric trace `T.d -> dualD P.d` is
independently formed from the inverse S4 comparison.

The actual integral cone determinant of the new inverse,
`arithmeticOriginalTopExtGeometricModelDeterminant`,
is compared with the original S6 determinant via the
previously proved `twoTermDetTransport_comp` law:

    arithmeticOriginalTopExtGeometricModelDeterminant_eq_SERRE.

It is an equality of the actual determinant-line maps over
O_K, with the original model coordinates, not equality
of Picard classes or an arbitrary scalar equation.

The new
`ArithmeticOriginalTopExtGeometricTraceHomotopy.lean`
constructs actual S4 target-model homotopies in both
orientations from `modelComparisonAlong_comp/id` and the
strict original Cech sheaf-iso inverses. It then supplies
the exact original S6 geometric trace/inverse homotopy
on `dualD P.d` through the unchanged geometric roof:

    arithmeticOriginalTopExtGeometricTrace_inverse_homotopy.

This last construction reuses the true original geometric
Serre trace; no replacement functional or `hTrace`
parameter has been introduced.

## C. Exact verification boundary and remaining math

Focused UNEXECUTED audits:
`Verification/CommonCechH1NaturalityAudit.lean`,
`ArithmeticOriginalTopExtDerivedH1NaturalityAudit.lean`,
`ArithmeticOriginalTopExtGeometricTraceAudit.lean`.

Previously published independent passing receipts for
`OriginalAffineConormalDifferentialFormula`,
`OriginalAffineKaehlerProjectionFormula`, and
`OriginalGlobalConormalCokernel` are preserved and
unchanged. These checks DO NOT cover any new source above.

**The general DRR/Mumford proof remains incomplete.**
After compiling and axiom-auditing this exact chain, the
next substantive mathematical gate is to prove the
embedded original top-Ext and trace equal the INTRINSIC
relative Grothendieck dualizing complex and trace,
INDEPENDENT of projective embedding. Then:
1. construct ONE actual canonical generic Mumford section on
   the original lambda and native finite-flat-norm Deligne
   pairing lines, with exponent-13 comparison and all signs;
2. prove the finite-prime orders of that same section,
   including original singular lci cotangent corrections;
3. prove the SAME map's GAGA/Serre residue and Quillen/Deligne
   metric isometry, eliminate the infinite defect, and derive
   the absolute arithmetic-degree identity.

No claim of unconditional Mumford, full Grothendieck duality,
analytic norm comparison or absolute arithmetic DRR is made.
