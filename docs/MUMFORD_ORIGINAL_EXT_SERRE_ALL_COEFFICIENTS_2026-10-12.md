# DRR/Mumford — Original top-Ext Serre trace for every coefficient line

**Source-only iteration, October 12, 2026.**
Existing branch `codex/mumford-branch`, no new branch, no Lean/Lake
compilation, no Actions, no executed axiom audit. This report describes
SOURCE PROOF CANDIDATES ONLY.

## New original geometric producers

### 1. A real original top-Ext Serre coefficient sheaf for *every* L

`RequestProject/SerreLambda/ArithmeticOriginalTopExtSerreTarget.lean`

Original, FIXED geometric objects:

- `arithmeticOriginalTopExtDescent C`: the previously constructed
  original regular-immersion top-Yoneda-Ext line sheaf;
- `arithmeticAmbientCanonical C`: original projective
  `O(-N-1)` pulled back through the original embedding;
- `lineInverse L hL`: the independently constructed, evaluation-
  normalized inverse of the ORIGINAL invertible coefficient sheaf.

Define the actual module sheaf
`topExtSerre(L) = sheafTensor (arithmeticOriginalTopExtAdjunction C)
                                  (lineInverse L hL)`.
The canonical isomorphism from the original S6
`arithmeticSerreTarget C L hL = omegaAdj C ⊗ L⁻¹`
is `sheafTensorIso ((arithmeticOriginalTopExtAdjunctionIso C).symm)
(Iso.refl _)`; nothing arbitrary is introduced.

New declarations include:
- `arithmeticOriginalTopExtSerreTargetIso` and local rank one;
- `arithmeticOriginalTopExtSerreTargetMap_id/comp`;
- `arithmeticOriginalTopExtSerreTargetIso_naturality`, an actual
  commuting sheaf map square for EVERY `L → L'`;
- `arithmeticOriginalTopExtSerreTripleSection_normalization`:
  exact original Yoneda Ext, ambient canonical and inverse-L
  pure-section correspondence with coefficient 1.

### 2. Actual original S4 two-term map and S6 integral determinant

`RequestProject/SerreLambda/ArithmeticOriginalTopExtSerreDeterminant.lean`

The old and new original coefficient sheaves are compared by the
actual `commonCechTruncationMap` on the original ambient pushforward
Cech **C0 → Z1**. The precise declaration
`arithmeticOriginalTopExtSerreCechComparison`
is a `TwoTermHom` of the real S4 complexes.

We construct its literal inverse via the inverse of the sheaf
isomorphism, and source-level identities
`..._leftInverse` and `..._rightInverse` prove it is
strictly invertible **before homology**. No separate H0/H1
map is passed in by the caller.

`arithmeticOriginalTopExtSerreCechComparison_naturality`
is the full two-term chain map square, deduced from the
actual sheaf naturality and the existing
`commonCechTruncationMap_comp` theorem.

The integral determinant map for arbitrary L is
`SERRE_lambda_originalTopExt C L hL`, the original chosen
S6 geometric residue-trace map `SERRE_lambda` followed by
the determinant transport from the real coefficient sheaf iso.
`...Transport_eq_CechDeterminant` identifies it with
`modelDeterminantAlong` for the actual S4 comparison map
and the original four integral lattices.

The equality `SERRE_lambda_originalTopExt_eq_recomputed_geometric`
recovers the independent actual finite-model geometric trace.
`SERRE_lambda_originalTopExt_eq_cover_family` recovers the
original finite-affine-cover trace family. This is not the
construction of a new trace or an independent unit normalization.

### 3. Actual algebraic sheaf cohomology H0/H1

`RequestProject/SerreLambda/ArithmeticOriginalTopExtCohomology.lean`
and `ArithmeticOriginalTopExtCohomologyNaturality.lean`.

The two-term quasi-isomorphism's H0 and H1 are instantiated as
genuine `O_K`-linear equivalences of the original kernels and
FULL cokernels. Then the existing S4
`commonCechTruncationH0/H1` identifications transport them to
the original derived sheaf cohomology modules
`HR(baseHom C.f, _, 0)` and `HR(baseHom C.f, _, 1)`.
In particular, the H1 map is not a torsion-free replacement.

`arithmeticOriginalTopExtSerreSheafH0Equiv_eq_originalMap`
shows the constructed H0 map is exactly the native sheaf
cohomology map `TwistGeneration.cohomologyLinearMap`
from the original sheaf isomorphism. Both Čech H0 and
full H1 maps satisfy naturality for original coefficient maps.

## Evidence boundary and precise remaining gates

Successful independently published receipts for the OLD
`OriginalAffineConormalDifferentialFormula`,
`OriginalAffineKaehlerProjectionFormula`, and
`OriginalGlobalConormalCokernel` exist in this branch.
They do NOT certify any new declarations above.

The new sources and staged `Verification/ArithmeticOriginalTopExt*Audit.lean`
files have NOT been compiled, executed or audited. They are not
promoted to `checked`. The included `#print axioms` commands
exist only as future focused checks.

**Next mathematical gates**, distinct from the present result:

1. Identify the existing ORIGINAL embedded top-Ext adjunction and
   chosen S6 algebraic residue trace with the intrinsic relative
   Grothendieck dualizing COMPLEX/trace. Prove independence of the
   ambient closed embedding, not only change of regular equations.
   Prove native H1 sheaf-cohomology map naturality if needed
   downstream, rather than inferring it solely from an H1 dimension.
2. Construct ONE canonical generic Mumford section on the original
   determinant/finite-flat-norm Deligne pairing, including the
   general-genus exponent-13 identification. Prove the finite-prime
   orders of THAT SAME section against the original nodal/lci
   cotangent correction. Local node lengths and abstract lattice
   descent already exist but do not imply this statement.
3. Compare the ORIGINAL algebraic Serre residue/cup trace to
   the oriented GAGA/analytic pairing and Quillen/Deligne metric
   of THAT SAME canonical map. Only then cancel the infinite
   defect in the original arithmetic-degree ledger.

No full Mumford, intrinsic Grothendieck duality, GAGA trace
normalization, Quillen isometry or unconditional arithmetic DRR
is claimed in this source-only iteration.
