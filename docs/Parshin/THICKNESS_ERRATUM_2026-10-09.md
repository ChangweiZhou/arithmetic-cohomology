# Reduced-node/thickness erratum: verified algebra and corrected acceptance gates

Source: `PARSHIN_THICKNESS_ERRATUM_2026-10-09.md`, supplied by the user and preserved with its SHA256 under `docs/Parshin/sources/thickness-erratum/`. Its proposed edits are research material; the task is to formalize the relevant corrections.

## Source audit

Parshin's original paper distinguishes the singularities left after contracting (-2)-curves on printed page 251; equations (9)–(10) use the contracted convention, with the stated rationality requirement on singularities. The geometric correction in equation (4) has an outer factor 3. Source: [Parshin, pp. 250–252](https://www.mathnet.ru/php/getFT.phtml?jrnid=sm&option_lang=rus&paperid=1608&what=fullteng).

De Jong's Proposition 9.3 identifies chi18 order with twice the Petri index plus twice the weighted graph boundary. Proposition 9.6 states the index/contact comparison and explicitly gives a proof sketch. These are externally published geometric statements, not new internally constructed theorems here. Source: [de Jong, sections 8–9](https://link.springer.com/article/10.1007/s40993-018-0131-0).

Noether and Faltings delta normalizations vary with the metric convention. The Lean interface retains a separate `logConstant` rather than silently identifying all height conventions. To specialize to the supplied note's convention, take it to be log(2 pi) and separately produce the exact geometric identities.

## New Lean producers

Namespace: `ArithCoh.Parshin.ThicknessErratum`.

### Boundary.lean

`D_thick` and `R_contracted` are distinct actual finite sums over the supplied geometric edge set. The weights carry residue and absolute-degree normalization. `boundary_gap` proves

```
D_thick - R_contracted = sum_e (m_e-1) w_e.
```

The gap is nonnegative for positive integer thicknesses and nonnegative weights. `ResolutionNodes m` is the genuine finite sigma type of subdivided-edge node indices; its cardinality is the sum of thicknesses. This is a combinatorial construction, not a construction of a minimal regular resolution. Thickness multiplication under a supplied ramification index is proved; a global base-change identification is not assumed to follow from this alone.

`target_change` works for any real coefficient. `orbifold_factor` preserves the outer factor 3 in the entire finite correction. Topological Euler characteristics and quotient-group invariants must still be identified geometrically.

### Ledger.lean

`SameMetricLedger` exposes the two independent hypotheses:

```
18 h_F = 2 Ind_Petri + 2 D - S_chi
12 h_F = W + D + delta_F_arch - 12 logConstant.
```

The thick and reduced ledgers are proved, including the extra `+3(D-R)`. The H/contact version requires the explicit additional hypothesis `Ind_Petri=H+2D1`; it does not import de Jong 9.6 as an axiom.

`reduced_acceptance_iff` proves precisely

```
W <= 3(R+delta) + 4 c2 d + c3
iff
Ind_Petri <= -D/4 + 9R/4 + 3 Psi + 3 c2 d + 3c3/4.
```

A numerical counterexample shows why satisfying the weaker condition with `-D/4` omitted does not imply the original condition. This is a logical counterexample, not an arithmetic curve.

The separate `witness_sufficient` theorem combines a supplied global Hodge-height comparison, same-model Noether equality and one correlated witness bound. It keeps the metric constants explicit. Primitive local minors do not produce its global witness premise.

### K4.lean

The finite sums on `Fin 6` give `D=6 k weight`, `R=6 weight`. With Petri index zero, the exact finite reduced term is `(2k-18) weight`, whereas the thick term is `-16k weight`. Positivity is equivalent to `k>9` for positive weight. The finite reduced term is unbounded as natural k grows.

The general `uniform_nodes_term` theorem gives `nodes*(k/3-3)*weight` for any uniform node collection; the K4 formula is its six-node instance. These statements require the separate node/thickness geometric realization when applied to a curve. They neither establish a realizable global family with controlled remaining terms nor contradict a global inequality. The remaining signed contributions can determine either global sign in the absence of further constraints.

### QuadraticDuality.lean

This module uses the actual algebra `AdjoinRoot(X^2-c)` over an arbitrary nontrivial commutative ring and its actual power basis. It constructs the coefficient-of-y functional and proves the actual multiplication/trace matrices:

```
residue Gram = [[0,1],[1,0]], determinant -1
trace Gram   = [[2,0],[0,2c]], determinant 4c.
```

The formal derivative evaluated at the root is `2y`. The identity `trace(g)=residue(2y*g)` is proved from the basis and multiplication matrix. Over a field with 2 and c nonzero, the explicit element `y/(2c)` is proved inverse to that different, and

```
residue(g) = trace((y/(2c))*g).
```

Taking c=p^m yields the note's `4p^m` trace determinant while the residue determinant remains a unit. There is no claim that a perfect coefficient pairing removes the arithmetic differential, integral-lattice or metric correction. General-degree monic residue duality is being developed separately in PetriTraceDuality and is not imported from its uncommitted files.

## Repository interpretation corrections

The two committed `PETRI_BRANCH` reports have appended clarifications of `+3(D-R)`, the K4 finite coefficient and the remaining globally correlated costs. Their earlier local algebra and audits remain valid. Archived handoff files are preserved unchanged rather than rewriting evidence with existing source hashes. Historical weighted-boundary conditional theorems remain valid as stated; they cannot be relabeled as reduced-conductor theorems.

No actual stable-model resolution, geometric modular-height identity, full arithmetic Noether theorem, global Hodge witness producer or global reduced Parshin inequality is proved by this round.

## Verification

Run `python3 scripts/check_parshin_thickness_erratum.py`. The focused build audits every declaration in all four new proof modules, recursively checks its axiom dependencies and freezes the local Lean import closure, compiler chain and build configuration. The accompanying verification JSON and build log record the final outcome. No full-repository rebuild is claimed.

Final verification: PASS, 3109 focused Lake jobs, four modules and 99 declarations recursively audited; only propext, Classical.choice and Quot.sound. Seven local Lean source files and compiler/configuration hashes unchanged. No forbidden proof escapes.
