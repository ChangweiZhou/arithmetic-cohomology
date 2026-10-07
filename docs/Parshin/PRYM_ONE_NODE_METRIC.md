# One-node Prym metric: checked algebra and conditional analytic conclusion

The supplied note helps: it separates integral generation from metric cost at an ordinary hyperelliptic node. A unit minor proves integral surjectivity, but its contributing source sections can have growing Hodge norms. The four-Prym/full packet metric therefore needs a weighted limiting-rank calculation, beyond the earlier unweighted rank calculation.

The new Lean package is `RequestProject/Parshin/PrymOneNodeMetric.lean`. It is deliberately separate from the concurrent triple-cluster work. The supplied LaTeX and Python files are preserved unchanged in `sources/prym-one-node-metric/`.

## Main theorem and its precise scope

`one_node_metric_asymptotics` proves the following implication. Let

- `A` be a six-row multiplication matrix, `G` its source Gram matrix;
- `D` be the invertible, self-adjoint source normalization;
- `N = diag(L,1,1,1,1,1)`, with `L` eventually positive;
- `N A D → Z`, and `D G D → G₀`, with `G₀` positive definite;
- six selected columns of `Z` be the explicit mixed central-fiber minor, with only the node coordinate retained in its toric-square column;
- the outer branch parameters entering that minor be nonzero and separated.

Writing `Q = A G⁻¹ A*` and `c = det(Z G₀⁻¹ Z*).re`, Lean derives

\[
 c>0,\qquad L^2\det Q\longrightarrow c,
\]

\[
 \frac{\|e\|_Q}{L}\longrightarrow c^{-1/2},\qquad
 \log\|e\|_Q-\log L\longrightarrow-\tfrac12\log c.
\]

Here the determinant quotient norm is `(sqrt (det Q).re)⁻¹`. For `L = log(1/|t|)`, this gives the claimed logarithmic growth. The final determinant exponent and positivity of `c` are conclusions, not assumptions. The proof uses an actual polynomial minor to establish limiting rank, rather than assuming full limiting rank.

**This is a conditional theorem about matrices and limits.** It does not construct a plumbing family, the Prym Hodge metric, or a stable bicanonical bundle in Lean. Applying it to the geometric four-Prym/full packet still requires proving the two displayed normalized limits, positive definiteness of the normalized source limit, and the identification of the selected columns. Those are stated hypotheses, not added axioms.

## What is kernel checked

| Module | Result |
|---|---|
| `TensorMetric` | Restriction of `H ⊗ H` along `uv = (u⊗v+v⊗u)/2` gives the stated symmetric-square Gram matrix; Hermitian symmetry and injective inclusion. |
| `SymmetricSquare` | `det Sym²Gram(H) = (det H)³/2`; the mixed basis vector has squared norm `1/2` for `H=1`; exact normalization and convergence of the Gram matrix and its inverse from normalized Hodge limits. |
| `Census` | Canonical branch-subset labels: 63 Pryms, 30 with one prescribed toric direction and 33 with none; 189 columns with weights `(129,30,30)`; old/repair and selected-minor weight calculations. These are combinatorial weights, whose Hodge interpretation requires geometry. |
| `Products` | Universal old determinant, universal mixed determinant, central mixed invertibility/surjectivity, old central image equal to the node-functional kernel and rank five, and the common residue-factor identity. |
| `LeadingMinor` | Deleting the bounded-component coordinates of the toric-square column preserves the central mixed determinant; the resulting six columns still prove full limiting rank. |
| `Limits` | Exact normalization covariance for the actual source metric, matrix-inverse continuity, scaled determinant limit, positivity, quotient-norm limit and convergent logarithmic correction. |
| `Results` | The combined implication above, using the actual mixed-minor certificate. |

In particular the selected determinant is

\[
(a-t)(t-b_6)(t-b_7)(t-b_8)(a-b_6)(a-b_7)(a-b_8).
\]

It is a unit at `t=0` under the specified separation conditions. Its total metric weight is two. The old pair has rank five at the central fiber. These facts explain why a mixed selection can be metrically better than using all columns of the repair pair.

## Python evidence

The attached verifier passes all **35 check groups**, including **84** collision-placement rank checks and **30** residue-factor identities. Its complete JSON output is archived beside the source. It checks exact polynomials, the finite label census, Hermitian identities, and leading-weight model matrices. Its model source metric is not an evaluation of actual Hodge periods. Some final scalar normalization checks merely record arithmetic identities; the count of check groups is not a count of independent analytic proofs.

The following manuscript statements have supplementary Python checks but are **not asserted here as fully geometric Lean theorems**:

- the full 189-column geometric filtration has ranks `5,5,6`;
- the whole old pair has norm order `|t|⁻¹`;
- the whole repair pair has norm order `L^(3/2)`;
- the geometric full/four-packet leading matrix splits as a node scalar and a positive five-dimensional block;
- the geometric full node coefficient is `30 |g(0)|²/(16π²)`;
- all estimates are uniform over the stated compact sets of separated outer branch data.

The Lean package proves ingredients for these statements, including census, the residue-factor identity and actual old/mixed polynomial ranks. It does not silently identify the Python model with the geometric metric.

## Analytic assessment and usefulness for genus three

The logarithmic Hodge behavior is consistent with existing one-node plumbing machinery: [Hu–Norton, §5.1.2](https://arxiv.org/pdf/1706.05366) describes the logarithmic degenerating period and limiting component periods, and [de Jong, Proposition 11.2](https://arxiv.org/pdf/1511.06567) gives the corresponding logarithmic period block. These support the expected input shape; they do not automatically prove every normalization and compact-uniform estimate used in this particular note.

The note's normalization is internally consistent: a collar contributes `2π |res|² log(1/|q|)` for the usual Hodge metric, while `q` is a unit times `t²`, giving `4π |res|² L`. The tensor-quotient convention accounts for the mixed `1/2`. Keeping the actual non-diagonal Hodge matrix until normalization avoids treating the original basis as orthogonal without justification. The symmetric-square limit lemma formalizes that latter step once the normalized Hodge limit is supplied.

This gives a useful metric test at one ordinary hyperelliptic nonseparating node. It does not cover multiple nodes, nested clusters, separating boundaries, nonhyperelliptic curves, or all of the compactified genus-three moduli space. The leading constant retains normalized-component Hodge data through `G₀`; the node graph alone does not determine it.

The next concrete geometric task is to establish `NAD → Z` and `DGD → G₀` for the actual packet, with the stated cover/factor metric normalization and uniformity. After that, the matrix-to-norm deduction can be reused without changing its proof.

## Reproduce

```sh
lake build RequestProject.Parshin.PrymOneNodeMetric
lake env lean RequestProject/Parshin/PrymOneNodeMetric/Audit.lean > /tmp/prym-one-node-axioms.log
python3 scripts/check_axioms.py RequestProject/Parshin/PrymOneNodeMetric/Audit.lean /tmp/prym-one-node-axioms.log
python3 docs/Parshin/sources/prym-one-node-metric/verify_prym_one_node_metric.py
```

The last command requires SymPy. Validation in this session used the existing `/private/tmp/prym-mixed-venv/bin/python` interpreter, with SymPy 1.14.0. Scoped source hashes, source-gate results, declaration counts and fresh axiom receipts are recorded in `PRYM_ONE_NODE_METRIC.validation.json` and `PRYM_ONE_NODE_METRIC.axioms.log`.
