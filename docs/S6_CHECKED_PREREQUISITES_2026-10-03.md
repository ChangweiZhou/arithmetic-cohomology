# S6 checked prerequisites: bounded checkpoint

This checkpoint starts from the frozen S5C algebraic acceptance commit `f6a3021327e5bfae0e758b3c6fd8053b24c9d3fc`, on `iteration-10-sparkie-s6-serre-lambda`. It imports only the required checked S5A Čech/Laurent and S5B chosen-embedding cores. It does not reopen arbitrary bounded SD3 or require embedding independence.

## Checked implementation scope

The checkpoint contains 19 newly checked implementation leaves, their necessary frozen source dependency delta, focused receipts/logs, and explicit endpoint audits.

- **Amplitude prerequisites (7 leaves):** actual all-degree cohomology vanishing for a supplied two-affine cover; the genuinely stronger ambient-P¹ arithmetic regression; base-flatness of the actual full Čech terms; exact scalar-reduction/Nakayama detection; actual categorical Čech homology comparisons in every degree under the stated acyclic-cover hypotheses; finiteness of the closed complement avoiding generic points on a noetherian curve; and homogeneous avoidance/basic-affine neighborhoods in actual Proj without an infinite-field assumption.
- **Regular immersion and local duality prerequisites (9 leaves):** dual conormal-frame transformation and normal-determinant comparison; the actual recursively finite free equation complex and its proved exactness; the actual quotient's projective-dimension bound; the bound for finite projective quotient coefficients by a constructed retract; actual Hom precomposition and top-Hom quotient computation; and actual Yoneda dimension-shifting maps through every retained short-exact row. The top Hom quotient is not merely renamed Ext, and this checkpoint does not yet claim their final top-Ext identification or all lower Hom vanishing.
- **Tail/atomic prerequisites (3 leaves):** the normalized S5A finite-projective coefficient determinant duality; projectivity of the depth-c syzygy in actual short-exact projective rows when the starting projective-dimension bound is supplied; and finite projectivity of actual affine line-bundle sections, derived from genuine frames/localization and finite presentation.

The source/import/artifact manifest gives exact file hashes and the scope of each focused check. Unchecked local drafts are excluded from the published source delta.

## Open mathematical gates

General AMP1 remains open for arbitrary arithmetic surfaces. The P¹ regression and the two-affine-cover theorem retain their explicit scope; they are not substitutes for the general result. Fibre-cover construction, actual residue/base-change compatibility and lifting to arithmetic cohomology remain integration work.

AMP2 remains open: the existing S4 two-term H⁰/H¹ model has not yet been identified with all of derived global sections. The checked full Čech comparisons provide prerequisites, not a claimed completed S4 derived comparison.

TAIL1 and TAIL2 remain open geometrically. The S3B row indexing is `K(j+1) → E(j) → K(j)`, with `K(0)=F`. A projective terminal syzygy is not zero. Every actual terminal object and its dual contribution must remain until a proved theorem justifies its use or removal. The affine row/regular-immersion chart bridges and actual twist-term projectivity are still integration work; no tail is erased using ambient high-degree vanishing alone.

The actual chosen-embedding trace/evaluation comparison, all-degree relative duality, SERRE-lambda, intrinsic embedding-independent omegaRel, and Mumford normalization are not concluded here. Local determinant-frame identities alone do not prove uniqueness or embedding independence of a dualizing object.

## Verification

The fixed Lean/Mathlib toolchain is unchanged. Each published new implementation source has a successful, unchanged-source/import focused check and matched proof artifacts. Three fresh checkpoint audits request 26 amplitude endpoints, 98 local regular-immersion endpoints, and 6 tail/atomic endpoints. Their exact requests and standard-axiom closure results are in `verification/s6-prerequisites-20261003/AXIOM_GATE.json`. An earlier 23-request conormal audit is also retained as evidence, without inflating the fresh 130-request count.

These are scoped leaf checks and endpoint audits. No whole-repository build, fresh whole-project acceptance, or GitHub CI run is claimed. S5C remains frozen with its original bounded algebraic acceptance scope.
