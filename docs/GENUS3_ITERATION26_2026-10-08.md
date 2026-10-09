# Genus-three iteration XXVI: epsilon transport and the adelic selection wall

## Formalized scope

The two supplied research handoffs are archived unchanged in `docs/Parshin/sources/iteration-twenty-six`, with SHA-256 hashes. Four producer modules are imported by `RequestProject.Parshin.IterationTwentySix`.

- `EpsilonCone`: decomposes an actual finite length vector into coordinate rays, proves the finite-sum superadditivity deduction, and derives the genus-three baseline `(2/9) sum(nonbridge lengths) + (5/3) sum(bridge lengths)` from explicitly named axis values and homogeneity. Homogeneity also proves zero jump on proportional rays, ruling out any universal strictly positive saving proportional to total mass.
- `BoundaryContinuity`: constructs strictly positive approximations to nonnegative lengths and passes the superadditive inequality through a continuous limit. Zero-length edges are therefore covered by the deduction; this is not a new assumption of superadditivity at contracted edges.
- `OddEpsilon`: for the displayed logarithmic expression in the handoff, proves for every real `N >= 3` an explicit remainder bounded by `9/N^2`, and proves convergence of the constant term to `log 3 - (2/3) log 2`. A separate theorem transports a bounded prime-two correction to an O(1) growth estimate; boundedness alone is not claimed to give convergence.
- `FubiniStudyWall`: uses the actual Euclidean point `(N,1)`, normalized coordinate norms, and primitive integer coordinate ideal. Height is unbounded although one coordinate norm is uniformly at least `1/sqrt 2`. The finite contribution of that large coordinate is an actual prime-factorization sum equal to `log N`. Each section's finite and infinite costs give the same global height when kept correlated. Independent local minimization loses that correlation.

These are reusable analytic/algebraic deductions and a concrete countermodel, rather than numerical spot checks or coefficient ledgers.

## Literature and geometric boundaries

The handoff's superadditivity mechanism has a classical geometric source: [Burgos Gil–Holmes–de Jong, Positivity of the height jump divisor](https://arxiv.org/pdf/1701.00370), Theorems 4.7–4.8 and Proposition 4.9, provide Lear extension, effective jump and concavity under their stated hypotheses. [De Jong, Faltings delta-invariant and semistable degeneration](https://arxiv.org/pdf/1511.06567), Theorem 1.4(a), identifies the Lear correction with the graph epsilon invariant. Comparing the two coordinate directions with the diagonal yields the superadditive sign in the handoff. This reference comparison was checked on paper; it is not an instantiated Lean proof of Lear geometry.

The Lean cone theorems retain continuous/homogeneous/superadditive graph-function properties and the bridge/nonbridge axis values as explicit premises. They do not construct Zhang's epsilon function, classify all stable graphs, or prove those properties for an actual degeneration. In particular the baseline is not a uniform strict saving: proportional rays provide a proved obstruction.

Likewise, the odd-epsilon theorem proves the exact displayed real expression. Identifying it with actual stable-model node thicknesses and actual epsilon contributions remains a geometric task. The prime-two correction remains explicit. The Fubini–Study module constructs norms and integer costs, but does not construct an arithmetic projective scheme or an arithmetic line bundle.

The Kodaira-family scalar-section obstruction and the Noether/chi18 recombinations are not advertised as new Lean geometric producers: the former needs an actual family and line realization, and isolated coefficient algebra in the latter would not close that gap. Global Mumford/Quillen comparison and arithmetic genus-three BMY remain open.

## Verification

The reproducible focused gate is `python3 scripts/check_genus3_iteration26.py`. It freezes the local Lean import closure, source archives, build configuration, and compiler wrappers, scans for forbidden proof shortcuts, builds the exhaustive declaration audit, and rejects nonstandard axioms. The machine-readable receipt and complete focused build output sit beside this report. No full-repository build is claimed or required for this checkpoint.

Final gate: **passed**, 3,110 focused Lake jobs; **57 declarations** across four producer modules (16 + 6 + 15 + 20), including private/generated declarations. Recursive axiom audit: only `propext`, `Classical.choice`, `Quot.sound`. Nine local Lean files in the frozen import closure were unchanged, and the source scan found no forbidden tokens.
