# S6 current situation

This promotion checkpoint extends `a0285de6cb0141c2804b6f97c7ec4596e2121586` on
`iteration-10-sparkie-s6-serre-lambda`. It preserves Claude's commits and the
previous AMP1, strict AMP2, all-column trace, actual S3B matrix identification,
source K-projectivity, and concrete augmentation quasi-isomorphism.

**S6 is not complete.** The actual ambient trace and arithmetic torsion
regressions are checked. The common finite model and K-projective lifting core
and their final geometric specialization have passed focused compilation
and the twelve-name comparison audit. The geometric Ext transition/localization bridge and the
canonical integral determinant-line comparison remain missing.

## Checked results in this snapshot

- `TwoTermTraceRegression`, `TwistCechLaurentComplex`, and
  `TwoTermCechComparison` construct the actual two-column comparison for every
  morphism `O(a) → O(b)`, over a commutative ring and positive ambient dimension.
  The Laurent coordinates are actual complex isomorphisms, their sheaf-map
  naturality square is literal, and the polynomial total is identified with
  the actual Čech mapping cone. The trace maps to the full shifted module dual
  of that same cone and is a quasi-isomorphism.
- `p1X0ActualConeTraceMap_quasiIso` specializes this construction to the genuine
  multiplication map `X0 : O(-3) → O(-2)` on P1, retaining the horizontal
  differential and mapping-cone signs.
- `TorsionCokernelRegression` constructs the actual sheaf `F = O/2O` on P1 over
  Z, proves finite presentation and the genuine short exact sheaf sequence,
  and computes `H0(F) ≃ ZMod 2`.
- `TorsionCechConeRegression` proves a nonflat section module on an actual
  affine chart, and supplies both augmentation and trace quasi-isomorphisms
  for the same literal Čech cone of `O --2→ O`.
- `TorsionLaurentScalar` identifies the actual map's Laurent matrix with the
  constant 2. `P1TopResidue` gives the explicit residue representative and
  boundary primitive. `TorsionDualCohomology` computes the actual transposed
  total's degree-two homology by its residue quotient, then transports this
  through the actual trace map: the full `D1` dual of the actual cone has
  `H2 ≃ ZMod 2`, with a nonzero two-torsion witness.
- `TorsionOrdinaryDual` checks the fixed-degree signs and identifies `H1` of
  the ordinary full dual `D0` of the same cone with `ZMod 2`. Thus the ordinary
  and N=1 shifted degree conventions are both tested, and derived torsion is
  retained.
- `S3BProjectiveComparison` proves K-projectivity of the integer-extended S4
  finite projective model. Given its actual quasi-isomorphism into the same
  Čech target as S3B, it constructs a map to S3B with a genuine homotopy over
  that target. This map and its full shifted dual are quasi-isomorphisms.
  Both projective models supply the K-projectivity hypotheses; the Čech
  target is not assumed K-projective.
- `CommonCechFiniteModel` constructs the required finite projective model
  directly from the smart truncation of the actual ambient Čech complex of
  `i_*L`. Its inputs are a genuine projective flat arithmetic curve and a
  locally rank-one sheaf. Finiteness of H0/H1, torsion-freeness of H0, and
  amplitude are proved using existing geometric results. Its map
  `commonCechModelToFullZ` lands in the literal S3B augmentation target and is
  a quasi-isomorphism. No curve-atlas complex is identified by assertion with
  this ambient complex.

## Verification scope

The preceding checkpoint's thirteen new files under `RequestProject`, and the
three newly promoted/added checked modules in this checkpoint, passed focused checks with exact
source, recursive-input, and artifact hashes recorded in the sanitized
receipts. The already existing `KProjectiveDual` was checked as an actual new
dependency; its source is unchanged from the preserved base.

`TwoTermActualTraceAudit` prints eighteen full interfaces and named axiom
closures; `TorsionDerivedAudit` prints eight more. All twenty-six closures use
only `propext`, `Classical.choice`, and `Quot.sound`. These audits seal the
actual X0/torsion regression endpoints. The common-model existence/map, K-projectivity, actual comparison and
homotopy, both quasi-isomorphisms, transported ambient trace and integral
negative-transpose coordinates now have twelve additional standard-only
closures in `S3BFiniteComparisonAudit`. See
`S6_FINITE_MODEL_COMPARISON_2026-10-04.md` for the exact scope. No full project build or CI pass is claimed.

## Promotion of the preserved drafts

The two exact source copies recorded as unchecked in a0285de6 have now passed
focused compilation and the named comparison audit, without changing their
bytes. `ArithmeticS3BComparison.lean` and `FiniteModelShiftedDual.lean` are
promoted to their normal `RequestProject` module paths. The former draft copies
remain as a historical record under `drafts/s6-20261004/`.

The actual common P-to-S3B homotopy triangle, shifted-dual quasi-isomorphism,
ambient trace into D_N(P), and integral negative-transpose differential are
checked. This still does not supply the geometric Ext identification or the
canonical determinant-line comparison below. The existing integral
codifferent/compact-duality infrastructure and the remaining specific bridge
are inventoried in `S6_CODIFFERENT_SQUARE_AUDIT_2026-10-04.md`.

## Exact remaining geometric Ext bridge

Existing local regular-equation Ext computations, normalized top generators,
and descended quotient scalars are proved. Actual dual-conormal determinant
transitions are proved separately in `NormalDeterminantComparison`.
No natural comparison currently joins the actual Ext generators to those
dual-conormal sections.

The first missing API is a matrix-induced chain map on the **existing**
recursive `EquationTerm` complex. For regular equation lists f,g and
`g i = Σ j, a i j * f j`, its components must commute with the actual
`equationDifferential`, preserve the augmentation, and act on the top
generator by `det a`. The resulting required Yoneda identity is

`(Ext.mk₀ u).comp (equationExtTopGenerator f hf) (zero_add n)
  = a.det • equationExtTopGenerator g hg`.

With equal ideals this gives the inverse-determinant transition required by
the dual-conormal line. Existing generic `extClass_naturality`,
`Ext.mapExactFunctor`, and exact flat extension of scalars do not themselves
supply that chain comparison or determinant calculation.

Localization must likewise compare the actual retained resolution rows under
`ModuleCat.extendScalars`, preserve the top generator, and identify the
transported `Ext.mapExactFunctor` image with the localized generator.
`RegularSequenceHom` explicitly records last-equation-first recursion;
comparison of this ordering with the increasing conormal wedge and its sign
is still required. A new Koszul construction or generic Ext redevelopment is
not needed, but this concrete naturality cannot be assumed.

## Exact determinant-line limit

The current S5C/DRR model endpoints, including
`lambdaClass_eq_of_duality_qiso`, are equalities in `Pic R`. The actual
determinant lines in `RelativeCanonical` are conormal/normal sheaf lines;
they are not yet a functorial determinant-of-cohomology line for the finite
models. `DualityInterface` is explicitly conditional and class-level.

Canonical integral SERRE-lambda therefore still needs an actual line
isomorphism induced by the actual Serre comparison, with independence of
the permitted model choices, composition and homotopy compatibility, and the
required integral signs. An arbitrary Formality map or a Picard-class
equality cannot replace these data. A narrowly relevant proposed next lemma
is the determinant-one cone shear induced by a genuine `TwoTermHomotopy`;
it is only an audited construction plan in this snapshot.

The next checked endpoint should first finish the actual common-model/S3B
specialization and its dual coordinates, then the normalized geometric Ext
gluing and chosen-embedding Serre assembly, followed by the canonical integral
determinant-line comparison. No embedding independence, Mumford comparison,
new metric, or new cohomology theory is claimed.
