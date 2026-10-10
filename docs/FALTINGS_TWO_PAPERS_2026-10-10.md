# Faltings 1984 + 2021: independent formalization slice

Date: 2026-10-10
Branch: `codex/faltings-two-papers-20261010`
Base: `3bb71859cf82a801c7d6595b9e25213f6393621e`
Lean: 4.28.0, Mathlib `v4.28.0`.

## Epistemic status

**Lean compiler status: eleven individual source modules compiled successfully**
under the pinned Lean/Mathlib version in [focused GitHub Actions run 38070772263](https://github.com/ChangweiZhou/arithmetic-cohomology/actions/runs/38070772263).
The enclosing import root then failed solely because it used Lean 4's new
`module` mode to import legacy modules. That integration mismatch was
corrected in the following commits; see the [branch CI runs](https://github.com/ChangweiZhou/arithmetic-cohomology/actions)
for the latest full-build and axiom-receipt status. These are finite-graph
and algebraic proof declarations, *not* full formalizations of the two papers.
The environment here cannot run Lean locally; checking is performed by
pinned GitHub Actions. There are no deliberate `sorry`, `admit`,
`axiom`, or `native_decide` escapes in the new files. Full library build,
kernel axiom receipts, and source-policy scan are distinct acceptance gates.

Both attached source papers are by Gerd Faltings:

1. *Calculus on arithmetic surfaces*, Annals of Mathematics 119 (1984),
   387–424.
2. *Arakelov geometry on degenerating curves*, J. reine angew. Math. 771
   (2021), 65–84.

This is a subtheorem program, **not** a complete formal proof of either
paper. In particular, an identity between formal real variables does not
construct an Arakelov Green function, a Jacobian, or a Mumford isomorphism.

## 1984 crosswalk

| Paper | New source | Mathematical content | Status and sharp limitation |
|---|---|---|---|
| Theorem 1, pp. 395–397 | `Faltings/GreenInsertion.lean` | Literal integral divisor coefficients on a finite set; exact Green-kernel insertion increment and commutator; symmetry makes two insertions order-independent. | Finite Green-kernel algebra only. Singular analytic Green function, admissible determinant metric and global path-independence are not constructed. |
| Theorem 3, pp. 405–406 | `Faltings/RRVariation.lean` | Abstract symmetric biadditive intersection form; exact Riemann–Roch quadratic increment, vertical half-adjunction formula and Serre reflection. | Arithmetic cohomological Euler characteristic is NOT identified with this quadratic. Numerical variation only; no circular substitution of RR as an axiom. |
| Theorem 4(a), pp. 408–409 | `Faltings/IntersectionMatrix.lean` | From a symmetric component-intersection matrix with zero row sums and nonnegative off-diagonal entries, proves `(D,D)=-1/2 sum_ij M_ij (D_i-D_j)^2 <=0`. This starts from numerical intersection properties rather than defining negativity by fiat. | Identifying an actual arithmetic fibre's intersection matrix with these data remains geometric. |\n| Theorem 4(a), pp. 408–409 | `Faltings/SharedGraph.lean` | Actual incidence-gradient form, negative semidefiniteness, and radical equal to constants on a connected graph. | Does not identify a special fibre's true geometric intersection matrix with the graph Laplacian. Other parts of Theorem 4 (Néron–Tate, signature) remain open. |
| Theorems 5–6 | Existing `DRR`, `Mumford`, `FiniteHermitian`, `Archimedean` modules | Current repo has explicit Noether defect ledger and local node-cotangent correction. | Global geometric Mumford isomorphism and exact analytic metric comparisons are not proved by this slice; neither is relative-dualizing positivity. |
| Elliptic and zeta parts, §§7–8 | None new | Not tackled in this round. | Open. |

The 1984 Theorem 3 variation is not a substitute for exact-sequence
compatibility of the **actual** determinant-of-cohomology line. Existing
project files `RequestProject/DRR/LambdaExact.lean` (class-level) and
`RequestProject/FiniteHermitian/CohomologyDeterminant.lean`
(actual finite-dimensional determinant line) are complementary inputs.
An arithmetic-global hermitian determinant-line construction is still
required.

## 2021 crosswalk

| Paper | New source | Mathematical content | Status and sharp limitation |
|---|---|---|---|
| §5, pp. 73–79 | `Faltings/GreenSymmetry.lean` | Derives discrete Green's identity, self-adjoint Laplacian, nonpositive Green diagonal from exact energy, and symmetry of any mean-normalized graph Green kernel using its actual Poisson equation. | Requires a genuine Poisson solution, but assumes neither symmetry nor its diagonal sign; complex-fibre analytic comparison remains unproved. |\n| §5, pp. 73–76 | `Faltings/GraphPoisson.lean` | For any finite connected weighted graph: linearity of actual incidence Laplacian; uniqueness of Poisson solutions modulo constants; uniqueness after probability-mean-zero normalization. | No construction of analytic harmonic potentials on degenerating curves. |\n| Lemma 2, p. 74 | `Faltings/CycleProjection.lean` | For cycle rank 1: explicit weighted projection, exact orthogonality/variance/unique minimizer; sup-norm bounded independently of arbitrarily unequal positive lengths. | General graph cycle rank remains open. This is NOT a proof of the full Lemma 2 or Corollary 3. |
| Lemma 4, pp. 75–76 | `Faltings/EdgeSubdivision.lean` | Constructs the explicit three-vertex/two-edge Laplacian after inserting a point; proves the local Poisson bump with charges `r,-1,1-r`, its exact energy `s r(1-r)`, and the corrected midpoint value. | Concrete path model only; not the analytic-to-graph comparison or arbitrary network insertion. |\n| Lemma 4, pp. 75–76 | `Faltings/TentCorrection.lean` | Literal tent kernel `min(r(1-q),(1-r)q)`, piecewise formula, symmetry and positivity. | Continuum degeneration/blowup identification remains open. |
| Proposition 5, p. 78 | `Faltings/TentCorrection.lean` | Actual interval integrals of the literal tent: `r(1-r)/2` and `1/12`; one- and two-argument correction algebra. | Actual annular Arakelov measure and uniformly bounded metric remainder not built. |
| Theorem 7, pp. 82–83 | `Faltings/TwoVertexGreen.lean` | Separating one-node two-vertex Green kernel from Poisson equation + zero average; canonical energy `-s(a-b)^2/(a+b)^2`; linear delta coefficient `4sab/(a+b)`. | Graph model only. Does not prove the asymptotic comparison of the analytic delta invariant to the graph expression. |
| Theorem 7, p. 83 | `Faltings/OneLoopDelta.lean` | Nonseparating one-loop coefficient `(4g-1)/(3g)`, separated from `-6 log(det Y)`. | Still needs proof `det Y ∼ c s` (bounded log error) from actual periods, and the analytic-to-graph comparison. |
| Sections 2–4 | Existing graph and Archimedean modules | Some network and Dolbeault infrastructure already in repo. | Semiabelian period theory, theta norm estimates, Hodge residues on annuli not formalized here. |

## Printed-sign audit (2021, p. 83)

In the one separating edge example, the 2021 paper prints
`g_Gamma(A1,A2)=-s*g1*g2/g^2` alongside
`g_Gamma(A1,A1)=-s*g2^2/g^2` and
`g_Gamma(A2,A2)=-s*g1^2/g^2`.

However, for the paper's conventions `Delta g(A,-)=mu-delta_A` and
`sum_B mu(B)g(A,B)=0` (p. 79), the correct off-diagonal entry is
`+s*g1*g2/g^2`. Both the Poisson equation and the zero-mean equation
force this sign; with the printed negative sign the zero mean fails
when `s,g1,g2>0`. Moreover, the positive sign reproduces the printed
canonical energy and the final slope `4sg1g2/g` on p. 83.

`TwoVertexGreen.lean` makes this discrepancy executable as a regression
theorem after compilation, without modifying the source paper.

## Build and axiom acceptance gates

From the repository root, with the pinned Lean/Mathlib toolchain installed:

```bash
lake exe cache get
lake build RequestProject.Faltings
lake env lean RequestProject/Faltings/Audit.lean
python3 scripts/check_source.py
```

The `Audit.lean` checks are intentionally **separate from the existing
top-level project imports**. The original `RequestProject/Main.lean`
was not modified; this branch isolates the new work from Sparkie's
working tree. Once the Lean compiler accepts all theorems, inspect
their axiom receipts. A successful build would certify exactly the
stated algebraic/finite-graph theorems, not the open geometric bridges.

## Recommended next proofs, in dependency order

1. Compile this source with pinned Mathlib and repair every elaboration or
   API mismatch, recording exact command output and hashes.
2. Extend cycle projection to arbitrary finite connected weighted graphs
   with a uniform bound independent of every positive edge length, then
   formalize the perturbed-linear-system estimate of Corollary 3.
3. Produce the *actual* annular measure and residue-period decomposition
   from a smooth semistable family and bound remainders; identify the
   analytic Arakelov Green metric with graph model plus tent corrections.
4. Construct the 1984 admissible determinant-of-cohomology metric and the
   actual graph-to-arithmetic-fibre intersection identification. Connect
   its insertion isometries with the geometric `lambda` line from DRR.
5. Extend the arithmetic-global Mumford/Noether isomorphism at integral
   and archimedean places; only then attempt the complete Theorems 3–6
   of 1984 or Theorem 7 of 2021.

**No proof completion is claimed for either paper.**

## Source-image sign verification (p. 83)

The rendered (not merely OCR-extracted) page 83 prints **`-6 log(det Y)`**
in Theorem 7, and **`-6 log(s_e)`** for the one-loop example. The
original extracted PDF text has dropped the minus signs. The Lean model
`OneLoopDelta.lean` explicitly retains the negative coefficient, and it
must never be flipped to positive to match OCR. The separating-node
Green off-diagonal print inconsistency discussed above is a separate issue.
