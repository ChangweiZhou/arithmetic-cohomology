# DRR / Parshin handoff audit — 10 October 2026

## Frozen scope and provenance

This is a cross-branch provenance and logical-gap audit, **not** a new DRR
proof. It compares accepted `main@d89d5b223d64810781c0c401821ca3f34e1cae6b`
with Parshin `codex/parshin-picard-xl-20261009@eb8494cf53ad` and the
experimental DRR branch `codex/drr-spectral-determinant-line-bridge-20261010@8e7ef1557a2f`.
It reuses only genuine public interfaces, never an assertion extracted from a
markdown status line in place of a Lean theorem.

The intended curve-level target, fixed by `DRR_NORMALIZATION_AUDIT.md`, is

```
lambda_pi(L)^12 ~= O(Delta_pi) tensor <omega, omega>
                     tensor <L, L tensor omega^-1>^6
```

The exponent is **+6** in the determinant cross-effect convention. The
vertical discriminant factor is not removable for singular lci fibres.
An equality in `Pic(R)` is neither a canonical line isomorphism nor a
metrized isometry.

## Reusable Parshin results, without circular inference

1. `docs/Parshin/PRYM_S6_IMPORT_AUDIT.md` audits imports of 133 accepted S6
   sources plus 407 unchanged source files; the recursive S6 dependency closure
   and its kernel declarations are checked separately from local geometric
   realizations. Import success does **not** establish a GAGA comparison.
2. `docs/Parshin/PRYM_PRODUCER_BRIDGE.md` builds genuine rank-one sheaf
   determinant modules, including the degree-one lattice and their exact
   fractional-ideal coordinates; its packet has the form
   `lambda(omega^2)^63 tensor product_eta lambda(omega tensor eta)^(-6)`.
   The RR consumer retains **individual** metrized comparison/error inputs.
3. `docs/Parshin/PRYM_GRAM_METRIC_ADAPTER.md` retains the complete, not
   diagonalized Gram matrices. In an unsquared convention the determinant metric
   on `H0 ⊗ (H1)^(-1)` is `sqrt(det G0)/sqrt(det G1)`. It explicitly
   retains the acyclic finite-cochain-to-harmonic determinant correction.
   This is a concrete ingredient, **not** an already identified analytic
   determinant of an arbitrary geometric coefficient sheaf.
4. `docs/Parshin/PRYM_MECHANISM_AUDIT.md` rejects a naive modular-power
   shortcut: algebraic equal-weight identity need not extend isometrically
   across boundary components. The separating collar expansion has a genuine
   log-log term; unconditional positive partition lower bounds fail in that
   model. These are regressions to retain, not additional DRR premises.

## Actually available on main, not to reprove

- `ComplexFibreIntegratedFiniteWeakH1`, `ComplexFibreIntegratedHarmonicOneMetric`:
  actual finite weak H1, closed range and harmonic quotient isometry.
- `ComplexFibreIntegratedFullOneSpectrum` and
  `ComplexFibreIntegratedFullOneTraceLedger`: full original degree-one
  eigenbasis and a *numerical spectral-series* McKean-Singer identity.
  The verification update in `docs/DRR/FOURTH_ITERATION_WEAK_HODGE_TRACE_2026-10-10.md`
  records full-build/kernel receipts for those producers.
- `ComplexFibreIntegratedHeatZetaContinuation` and
  `ComplexFibreIntegratedZetaDeterminant`: constructed degree-zero
  positive-spectrum heat/zeta/determinant algebra with zero modes accounted for.
- `ComplexFibreAreaScalingCompletionUnitary`,
  `ComplexFibreAreaScalingClosedDbar`, and
  `ComplexFibreAreaScalingAdjointBijection`: genuine degree-zero unitary,
  original unbounded dbar graph and true adjoint domain/action under constant
  positive area scaling, checked upstream and integrated on main.
- `FiniteHermitian.CohomologyDeterminant`: actual finite complex
  determinant from cochains to kernel and full cokernel, with explicit
  differential determinant correction.

These results are **not** equivalent to Quillen or global DRR isometry.

## Narrow active source-level continuation

On the isolated branch `codex/drr-actual-laplacian-eigen-fix-20261010`:

- `ComplexFibreAreaScalingLaplacianEigen.lean` repairs the previous failing
  compiler equality at line 116 (associativity of complex scalars). It derives,
  from genuine unbounded operator domains,
  `U_c(Eigen(T_A^*T_A, lam)) subset Eigen(T_cA^*T_cA, lam/c)`.
- `ComplexFibreAreaScalingLaplacianEigenReverse.lean` attempts the converse
  from the checked **reverse** Hilbert-adjoint transport and the actual
  `U_c.symm`, with eigenvalue `c*lam`. This adds no spectral-array
  identification premise.

Separate pinned compiler and `#print axioms` gates:
- Forward: https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38086391907
- Reverse: https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38086690622

**Both are source-level candidates until these exact runs succeed.**
A `sorry`, custom axiom, or assumed eigenvalue bijection is not an
acceptable fix. Preserve main until validation.

## Remaining mathematically distinct DRR proof obligations

**Gate M2 (current)**. Close actual two-way spectral eigenspace transport and
connect it to indexed nonzero eigenvalues of the TWO separately constructed
resolvent Hilbert bases. A pointwise operator equation does not automatically
give a canonical reindexing of arbitrary basis indices. Only then may one
instantiate the existing `HeatConstructedZetaDeterminantScaling` hypotheses
for these actual geometric spectra; its general `hscale` is still an input.

**Gate Q (analytic determinant)**. Construct/identify the actual degree-one
heat semigroup operator and trace-class trace on the real degree-one Hilbert
space, rather than merely defining a matching numerical series. Identify the
spectral regularization with the metric on the actual finite harmonic
determinant line in the correct determinant/dual orientation. Preserve any
Bott--Chern/anomaly normalization as a separate theorem.

**Gate G (comparison)**. Establish complex analytic/algebraic H0/H1
GAGA isomorphisms for the actual coefficient line and compare the analytic
kernel/cokernel determinant to the accepted S6 finite-model *integral*
determinant lattice, including the acyclic comparison factor and torsion.

**Gate MUM (global arithmetic geometry)**. Construct canonical global
Mumford/Deligne determinant-line comparison and its vertical discriminant
correction with exact local multiplicities; verify integral base change and
unit/normalization data. A `Pic`-class relation, rationalization over a
number ring, and a conditional 13-fold line relation do not discharge this
gate.

**Gate I (metrized isometry)**. Prove variation and exact constant for the
genuine Quillen metric and the Deligne-pairing metric; complete the normalized
arithmetic DRR isometry. Parshin's individual RR comparisons may be
instantiated from this work *after* Gates Q/G/MUM/I, not beforehand.

There are legitimate dependencies among gates, but none may be closed by
renaming an explicitly supplied structure field or by matching only finite
rank, Picard class, scalar logarithm, or spectral series.

## Recovered geometric Mumford / Noether audits from the Parshin history

The earlier audit already settled several conditional algebraic subproblems
that should **not** be revisited as if unsolved.

- `docs/DRR_MUMFORD_NOETHER_BRIDGE_2026-10-08.txt`: the actual
  `Mumford/CoprimeComparison` and `DRR/Noether/PoweredComparison`
  theorems prove *powered fractional-lattice descent* and the numerical
  degree formula with its explicit infinite-place correction.
  One nonzero geometric powered comparison suffices for numerical Noether
  after its metric defect is computed; two coprime powered comparisons
  give a literal integral comparison map by Bézout. The existence of
  those **geometric powered comparisons** and their metric normalization
  is NOT produced by the algebra. This audit reports a successful
  8,057-job focused Lean gate and 40 checked declarations.
- `docs/DRR_MUMFORD_GEOMETRIC_PRODUCT_2026-10-09.txt`: genuine
  signed product rectangle, external tensor chart isomorphisms and
  all-degree Cech/double-complex identifications are constructed, and
  the real diagonal conormal transposition has sign minus.
  These are not a global geometric Mumford isomorphism, nor a claim
  that the nodal self-product diagonal is Cartier.
- `docs/DRR_MUMFORD_GEOMETRIC_RESOLUTION_2026-10-09.txt`
  and `docs/DRR_MUMFORD_GEOMETRIC_COHOMOLOGY_2026-10-09.txt`:
  the actual signed tensor and free-Yoneda resolution, original
  Ext/cohomology comparison, three-term surface finite projective
  determinant lattices retaining H2 and torsion, and homotopy
  invariance have already been constructed. The latter cohomology
  checkpoint supersedes the former document's earlier open
  augmented resolution item. Do not duplicate that work.
  No global stable-surface determinant descent or integral boundary
  extension is furnished by these local/geometric rectangles.
- The prime-specific and symmetric-square obstructions are real:
  characteristic two is not inverted in the integral quadratic
  chart, and the involution-sensitive B-line cannot be conflated
  with the full A-principal diagonal ideal. A node thickness,
  local conductor/discriminant and square-gluing identification
  must be proved, not treated as a generic smooth self-product.

These audits sharpen the MUM gate above: use the existing 2-power,
3-power, signed product and all-degree determinant infrastructure,
but build an ACTUAL comparison on the chosen geometric determinant
lattices and compute its Quillen/infinite-place defect. Repeating the
Bézout algebra or the double-complex cohomology is not a solution.
