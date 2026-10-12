# Faltings — next proof-dependency bisection: original global ideal and finite-flat frontier

Date: October 12, 2026 (America/New_York).
Repository: ChangweiZhou/arithmetic-cohomology.
Existing branch: codex/faltings-branch, starting head 86ae0b2cafe474a88d80ec99e6d9da44d75c0f16.
**No new branch, Lean compilation, Lake build, workflow, or axiom audit. Seven new Lean sources remain U (unverified candidates).**

## Endpoint and exact source boundary

The original ordered base and total space of the actual complex-fibre curve are

\[
B=X_\mathbb C\times_{\operatorname{Spec}\mathbb C}X_\mathbb C,\qquad
T=X_\mathbb C\times_{\operatorname{Spec}\mathbb C}B,\qquad
s_1,s_2:B\to T.
\]

With the genuine section ideals \(I_1=\ker(s_1)\), \(I_2=\ker(s_2)\),
the genuine product closed subscheme is
\(D=V(I_1I_2)\hookrightarrow T\) and its actual finite map is
\(d:D\to B\). The predecessor branch had source drafts of its existence,
properness, finiteness, exact affine filtration and canonical tensor quotient.

**The true remaining frontier is not another numerical determinant law.**
It is the global sheaf-level identification of the original incidence
evaluation kernel, across genuine restrictions and finite pushforward:
\[
\ker(d_*\mathcal O_D\to\mathcal O_B)
   \simeq s_2^*I_1.
\]
The existence of two topological points in a fibre does not establish
rank two; the colliding fibre is nonreduced.

## Seven new Lean modules and concrete progress

1. **ComplexFibreOriginalOrderedUniversalInvertibleIdeal.lean:** the existing original smooth-section theorem (section_local_equation) provides a regular Cartier equation at *every point of T*, including away from the section support. Specialize it to both TRUE tautological sections and obtain global invertibility of \(I_1\), \(I_2\), and \(I_1I_2\) as actual Scheme.IdealSheafData. Use existing regular-equation sheaf frame machinery to construct LocallyRankOne for all three genuine ideal module sheaves. No invertible-ideal hypothesis is supplied by a caller.

2. **ComplexFibreOriginalOrderedUniversalIteratedInsertion.lean:** specialize DRR.Divisor.insertionSequence_shortExact to the ACTUAL ideal module \(I_1\) and the TRUE second section, and similarly in reverse:
\[
0\to K_{12}\to I_1\to(s_2)_*s_2^* I_1\to0.
\]
Both are genuine sheaf-level exact sequences (source candidates). Actual pullback of the now constructed invertible ideals shows \(s_2^*I_1\) and \(s_1^*I_2\) are line modules on B. **Do not** yet identify \(K_{12}\) with \(I_1I_2\): that is the remaining comparison theorem.

3. **ComplexFibreOriginalOrderedUniversalProductQuotientRestriction.lean:** construct semilinear restriction maps for \(I/(IJ)\) along an arbitrary genuine ring map \(\rho:R\to S\) using Ideal.map_mul. Specialize to actual original sheaf ideals on every affine restriction \(U\subseteq V\) of T using Scheme.IdealSheafData.map_ideal. This is the missing *presheaf transition* for the existing canonical affine tensor quotient. It is not yet an isomorphism of O_T sheaves.

4. **ComplexFibreOriginalOrderedUniversalBasePushforward.lean:** exploit the ACTUAL section equations \(s_i\circ\pi=\mathrm{id}_B\), together with Mathlib pushforwardComp/pushforwardCongr/pushforwardId, to construct canonical isomorphisms
\[
\pi_*(s_i)_*F\simeq F,\quad
\pi_*(s_2)_*s_2^*I_1\simeq s_2^*I_1,\quad
\pi_*i_*\mathcal O_D\simeq d_*\mathcal O_D.
\]
These are real module-sheaf isomorphisms, not scalar surrogates.

5. **ComplexFibreOriginalOrderedUniversalIncidenceEvaluation.lean:** both genuine incidence lifts \(j_1,j_2:B\to D\) are actual closed immersions, proved from properness and their section identities. Insert their TRUE quotient schemes into the actual structure module of D to construct both genuine short exact sheaf sequences. Their quotient pushforwards to B canonically become \(\mathcal O_B\), producing both actual evaluation morphisms \(d_*\mathcal O_D\to\mathcal O_B\).

6. **ComplexFibreOriginalOrderedUniversalSplitEvaluation.lean:** give a direct categorical construction of the structure-sheaf evaluation for any genuine scheme section and prove the retraction identity. For the two ORIGINAL incidence sections this supplies
\[
\mathcal O_B \xrightarrow{d^\#} d_*\mathcal O_D
 \xrightarrow{\mathrm{ev}_{j_i}}\mathcal O_B
=\mathrm{id}_{\mathcal O_B}.
\]
Thus the evaluated sheaf map is split surjective (source candidate), with **no** flatness/rank assumption. The direct structure-sheaf evaluation and the incidence-insertion evaluation also require a map-level comparison; they are not silently identified definitionally.

7. **ComplexFibreOriginalOrderedUniversalAffineIncidenceKernel.lean:** apply the actual nested quotient-ring kernel theorem to the TRUE original affine maps
\[
R/(I_1I_2)\to R/I_1,\qquad
R/(I_1I_2)\to R/I_2.
\]
Their respective ring-hom kernels are the literal images of \(I_1\) and \(I_2\) modulo \(I_1I_2\). This is the original affine algebraic kernel of genuine incidence evaluation, including on the nonreduced diagonal, not an arbitrary tensor model.

## New first-missing-producer bisection

**M1. Global original sheaf comparison.** Construct the genuine O_T-module map and isomorphism
\[
K_{12}\simeq (I_1I_2).toModules,\qquad
\operatorname{coker}(I_1I_2\to I_1)\simeq (s_2)_*s_2^*I_1.
\]
The affine product-kernel theorem, canonical tensor quotient, semilinear affine restrictions, and genuine ideal-module frame atlas now provide explicit inputs. The assembled sheaf morphisms and their inverse on all genuine opens are still missing.

**M2. Supported exact row and exact finite base pushforward.** Construct on T with actual maps
\[
0\to (s_2)_*s_2^*I_1
  \to i_*\mathcal O_D
  \to (s_1)_*\mathcal O_B
  \to0.
\]
Then prove exactness after genuine finite support pushforward to B,
\[
0\to s_2^*I_1\to d_*\mathcal O_D\to\mathcal O_B\to0.
\]
**Do not** simply assert that pushing the earlier exact row containing \(I_1\) along
the proper, generally nonaffine \(\pi:T\to B\) remains exact. Use its supported
quotient row and the actual finite geometry. The identified split section
of \(d_*\mathcal O_D\to\mathcal O_B\) means that once its genuine kernel is
the invertible line \(s_2^*I_1\), local rank two follows without another
arbitrary splitting hypothesis.

**M3. Finite flat degree two.** Derive local O_B-free rank two of
\(d_*\mathcal O_D\), then the actual Flat d and relative rank-two
property, including collision. Do not insert these as assumed structure fields.

**M4. Symmetric-square descent and paper-level determinant.**
Scheme-theoretic swap of \(I_1I_2\), global Sym² descent, original
two-degree H0/H1 insertion filtration including connecting maps/torsion
and signs, original smooth Green O(p) metric, theta descent and
arithmetic horizontal RR increment remain distinct obligations.

## Independent older gaps (unchanged)

Vertical fibre-stalk kernel base change, component RR/adjunction and
multiplicities; infinite-place metric normalization and principal
divisor-generation; global Mumford/Noether section and its finite orders,
trace and Quillen metric; original effective-divisor/section classification
and arithmetic divisor zeta poles; Hodge index/height and volume results.
The separate 2021 degeneration paper still needs the actual analytic
semistable/plumbing family and uniform Green/period/delta asymptotics.

## Source-only acceptance

All seven files were statically inspected on the existing branch:
- their direct RequestProject imports exist;
- zero explicit declaration-level sorry, admit or axiom holes detected;
- raw parenthesis, bracket and brace counts balanced;
- no Lean kernel typecheck, compilation, axiom reports or GitHub Actions.

These checks do **not** certify proof elaboration or end-to-end correctness.
None of the original paper's major theorems is newly classified as completed.

**Net gain:** globally invertible original ideals, real second-stage sheaf
exact sequences, actual affine quotient restrictions, true base-pushforward
identifications, both split incidence evaluations, and the literal
affine kernels. The precise next missing edge is *globalizing the
incidence kernel as the original invertible line after finite pushforward*.
