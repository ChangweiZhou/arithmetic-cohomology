# Faltings 1984: primary-source audit and proof-first re-pivot

Date: 2026-10-10
Primary source: G. Faltings, *Calculus on Arithmetic Surfaces*, Annals of Mathematics 119 (1984), pp. 387–424 (user PDF, inspected section by section).
Base: main e6a77fc8fccd9143d5687c75f321a1404a5943da
This is a source-to-Lean audit, NOT a claim that any paper has been fully formalized.

## 0. Correcting previous overstatements

RequestProject/Faltings/Calculus/ArithmeticSurface.lean did NOT construct an arithmetic surface. Its ArithmeticSurface structure held only a genus and field degree. Its IntersectionPairing *assumed* symmetry, addition and real linearity; its eulerCharRR was only the expression deg(D)+1-g, not the Euler characteristic of actual cohomology modules equipped with Haar volumes. This file's documentation is corrected in this branch. Such abstract interface deductions do NOT establish Faltings 1984, Theorems 1 or 3.

## 1. The actual theorem-by-theorem dependency map

| Faltings 1984 | What the printed paper proves | What main actually supplies | Verdict |
|---|---|---|---|
| §2, pp.389–392 | Formal Arakelov divisors D_f + sum over infinity r_v F_v, Weil divisor and Green metrics, intersection by pullback to sections, vanishing for principal divisors | Mumford/SurfaceCartierIntersection has genuine local two-equation Cartier restriction; many DRR/Divisor modules have insertion sequences. Calculus/ArithmeticSurface is only numerical metadata and an assumed pairing. | Real global intersection pairing missing. This branch adds integral/real formal divisor coefficients; no scheme or metric construction claimed. |
| §3, pp.392–400, Thm 1 | Metrized determinant-of-cohomology line with point insertion isometry, theta/Jacobian descent, uniqueness up to a common scalar | Mumford/SurfaceGeometricDeterminantTransport constructs finite-model integral line transport given quasi-isomorphisms; Archimedean spectral operators have independent infrastructure | No proof that a *geometric, admissible* metric on these actual determinant lines has Faltings's insertion isometry and uniqueness. |
| §3, pp.400–403, Thm 2 | Uniform lower bound on section-ball volume through Green products and theta measure | Some Hilbert/spectral machinery, but no source-backed uniform volume estimate | Open |
| §4, pp.404–406, Thm 3 | Arithmetic RR: chi(L)=one half of (L,L-omega)+chi(O), using section insertion, finite-fibre adjunction, torsion modules and archimedean metric | DRR/HorizontalCube/RelativeRR proves relative class formula for actually represented signed horizontal lines; Mumford has finite complexes and determinant transports | Missing actual Haar/torsion Euler characteristic and normalization, unrestricted divisor generation and geometric metric insertion. No unconditional RR. |
| §5, pp.407–409, Thm 4(a) | F_v=sum_i a_i C_i, weighted fibre orthogonality, intersection negative semidefinite, zero radical multiples of full fibre | IntersectionMatrix and IntersectionMatrixRadical prove *row sum zero*, the reduced/rescaled matrix case | This branch extends to arbitrary positive multiplicities from sum_j M_ij a_j=0. Still needs geometric fibre matrix construction. |
| §5, pp.407–410, Thm 4(b–d) | Global vertical form, Neron–Tate height identification, signature and numerical triviality | Graph energy and projection machinery but no geometric Jacobian height comparison | Open |
| §5, p.410, Thm 5 | Positivity of the relative dualizing sheaf and lower bounds against effective divisors | RelativeCanonical and local adjunction work | Missing global Minkowski, arithmetic positivity, and height theorem |
| §6, pp.411–416, Thm 6 | Arithmetic Noether formula via moduli theta, boundary discriminant and metrized Mumford normalization | Considerable Mumford/DRR finite geometric and determinant model work is already on main | Missing actual global normalized isometry and boundary metric. Relative Picard-class DRR does not imply it. |
| §7, pp.417–420, Thm 7 | Explicit elliptic discriminant/eta normalization | Some Weierstrass/moduli infrastructure | Unverified as Faltings's global theorem |
| §8, pp.420–424, Thms 8–9 | Arithmetic-surface zeta-series convergence and divisor densities | No checked Faltings-specific realization identified | Open; do not confuse with spectral zeta regularization |

The paper's source itself identifies the theta divisor on the Jacobian as its main tool (Introduction, p.387) and stresses that the volumes at infinity are axiomatic (pp.387–388). In particular, the project should not quietly replace them by an unrelated Quillen norm or an abstract scalar metric.

## 2. Corrective source contributions in this branch

1. FormalArakelovDivisor.lean encodes (Prime ->_0 Z) x (InfinitePlace -> R), honestly distinguishing INTEGRAL finite divisor multiplicity from REAL infinite coefficients. The canonical decomposition and independence are proved. The actual codimension-one scheme point index, its associated Weil divisor and metric construction remain open.
2. WeightedFibreHodge.lean addresses the *non-unit multiplicities* printed in Faltings Theorem 4(a). From a symmetric matrix M, a_i>0, weighted fibre relation sum_j M_ij*a_j=0, and nonnegative off-diagonal entries, set N_ij=a_i*M_ij*a_j and b_i=u_i/a_i. Prove the exact weighted difference-square formula, (u,u)<=0, and for connected incidence (u,u)=0 if and only if u_i=c*a_i. Reuse the already checked row-zero/radical theorem; do not restate it as an axiom.
3. Correct documentation in ArithmeticSurface.lean, explicitly classifying its prior pairing and Euler-characteristic as assumed/model structures rather than constructed arithmetic geometry.

## 3. The revised critical path

Immediately after these correctness fixes, focus on Faltings 1984 **Theorem 1(iii)**: attach an actual admissible archimedean norm to the geometrically constructed determinant-line *section insertion* already developed through DRR/Divisor/CurveInsertionSequence and Mumford/SurfaceGeometricDeterminantTransport. Produce its metric compatibility rather than assuming a determinant-line isometry. Next construct the arithmetic Euler characteristic from actual H0/H1, Haar volumes and torsion and show the insertion increment required for Theorem 3. Continue to the height identification in Theorem 4(c), then Noether/positivity, not another 2021 graph lemma.

A local fibre matrix theorem never implies global Hodge index, RR, or Noether by itself. An abstract abstract-pairing field does not count as geometry. Archimedean spectral metric candidates do not automatically identify with the Faltings 1984 determinant volume. Preserve each difference as an explicit independent proof obligation.

## 4. Acceptance discipline

Pin to the repository's Lean 4.28/Mathlib lock and reuse existing Faltings workflow (no duplicate workflow):
- lake build RequestProject.Faltings
- lake env lean RequestProject/Faltings/Audit.lean
- python3 scripts/check_source.py

Only merge after green focused CI. Selected printed-axioms must be standard-only (propext, Classical.choice, Quot.sound). A focused build is NOT a full repository build or an external semantic comparator. Compare latest main and branch diffs immediately before merging: retain all accepted Mumford, DRR, Wentworth, Faltings developments from collaborators.
