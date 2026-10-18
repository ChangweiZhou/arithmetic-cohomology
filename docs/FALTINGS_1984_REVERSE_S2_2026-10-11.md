# Faltings 1984 — reverse §2 after conditional §3 / §4

Date: 2026-10-11. Branch: `codex/faltings-branch`, with NO merge to main.

**Status**: A new §2 CONDITIONAL FORMALIZATION PACKAGE was committed.
It consists of mathematical Lean proof *drafts*, without `sorry` or custom
axiom declarations detected statically. **NO LEAN TYPECHECK, KERNEL AUDIT,
OR GITHUB CI has been executed on these newly committed files.** They are
not yet accepted formal proofs and no original geometric paper endpoint
is claimed to be unconditional.

## Reverse critical path

§4 Faltings–Riemann–Roch (Theorem 3) reduces conditionally to §3
determinant-metric insertion plus arithmetic chi, vertical and infinite
Euler characteristic increments.

§3 Theorem 1/2 reverse lemmas now reduce conditionally to §2:
- the exact symmetric arithmetic pairing on Arakelov divisors;
- admissible metrics and the Green/residue self-pairing;
- invariance under rational principal changes of divisor presentation;
- compatible pullback to actual metrized rank-one fractional lattices
  along horizontal arithmetic sections.

This iteration constructs the formal finite-support pairing and proves
its structural laws FROM LOCAL INPUTS rather than assuming an
intersection pairing as a structure field.

## Committed proof files

1. `RequestProject/Faltings/Calculus/ArakelovPairingReverse.lean`

   On `FormalArakelovDivisor Prime (InfinitePlace K)`, the finite Weil
   coefficient group is literally `Prime ->₀ ℤ` and the infinite
   coefficients are real. The explicit construction is:

   ```
   B(D,E) = Σ_p Σ_q D_p E_q κ(p,q)
            + deg_K(D_fin) Σ_w mult(w) E_inf(w)
            + deg_K(E_fin) Σ_w mult(w) D_inf(w).
   ```

   `finiteKernelPair_add_left`, `finiteKernelPair_symm`,
   `arakelovPairingReverse_symm`,
   `arakelovPairingReverse_add_left`, and
   `arakelovPairingReverse_add_right` derive the symmetry and
   additivity; infinite-fibre pairs are zero. No automatic real-vector
   space structure is falsely imposed on integral Weil coefficients.

   `arakelovPairingReverse_base_principal_zero` derives zero
   pairing for the **base-field scalar** principal change by using
   the already proved genuine number-field product formula.
   This requires independent LOCAL trace identities:

   ```
   deg_K((div x)_fin)=0,
   finiteKernelPair((div x)_fin,D_fin)
       = -deg_K(D_fin) log FiniteMass(x),
   Σ_w mult(w) (div x)_inf,w = -log ArchimedeanMass(x).
   ```

   The two logarithms have the **same minus sign**, matching the
   standard finite valuation and `-log |x|_w` principal coefficient.
   Their sum vanishes because `FiniteMass(x)*ArchimedeanMass(x)=1`.
   These trace identities are the CONDITIONAL geometric inputs,
   not an assumed final principal-orthogonality equation.

2. `RequestProject/Faltings/Calculus/ArakelovLocalKernelReverse.lean`

   Supplies source-shaped κ from local `finiteCartierIntersectionLength`
   at selected proper intersection stalks, multiplied by
   `log # (O_K/P_z)`, plus the archimedean signed Green pairing
   with real/complex multiplicities. From `hLength` (the actual
   local Cartier quotient length certificate for DISTINCT prime
   components) and `hGreen` (reciprocity), the theorem derives
   arithmetic prime-kernel symmetry and hence the full finite-chart
   pairing symmetry. It REUSES the already proved local
   `finiteCartierIntersectionLength_swap`.

   **Diagonal firewall:** using `length(A/(f,f))` for
   self-intersection is generally impossible: that quotient can
   have dimension one and infinite length. Thus this file requires
   independent `selfFinite(p)` from original adjunction/moving
   geometry, and `g(p,p,w)` from a genuine diagonal Green
   regular part. Neither is replaced by zero or by a fake local
   length. The local producer is explicitly restricted to a
   finite labelled prime-support chart, with extension consistency
   under enlargements still open.

3. `RequestProject/Faltings/Calculus/ArakelovSectionGaugeReverse.lean`

   Reuses the actual `MetrizedFractionalLine.transport_degree`
   result from `ArakelovFractionalLineDegree.lean`. If the
   geometric pullback of `O(D+div f)` along a section is identified
   with transport by the induced NONZERO generic scalar `x`,
   then its arithmetic degree is proved invariant. If, separately,
   the pairing with that section equals the pullback degree, the
   corresponding intersection is proved invariant. The input
   `x` may equal `f|_s` or its inverse depending on the chosen
   `O(D)` trivialization convention; the actual hPullback
   comparison, not a sign guess, must determine it.

4. `RequestProject/Faltings/Calculus/ArakelovPrincipalPresentationReverse.lean`

   Uses the newly derived additivity and individual product-formula
   orthogonality to prove invariance under ANY FINITE LIST of
   nonzero base-scalar principal changes, rather than assuming
   quotient presentation invariance.

5. `RequestProject/Faltings/Calculus/ArakelovReverseS2Audit.lean`

   Narrow import/theorem/axiom audit driver, not executed. No new
   broad Faltings import or workflow was added.

## Scope of the actual geometric gaps

- `Prime` must become genuine height-one points on a regular surface,
  including coherence when a finite list of labelled primes is
  enlarged. `Z` must be the appropriate finite support of proper
  pairwise intersections, with real finite residue-degree factors.
- Construct `selfFinite(p)` by actual adjunction/moving, and
  `g(p,p,w)` from Faltings's correct residue/Green metric. Do not
  assume finite length of A/(f_p,f_p).
- Prove the actual finite-prime/Green kernel realizes O(D)'s
  archimedean metric, and its generic degree is geometric.
- Construct true principal Weil divisors of **arbitrary rational
  functions on the surface** and their local finite/infinite
  trace identities. The package currently covers base scalars
  and sectionwise rational gauge changes, NOT all K(X)×.
- Identify the actual pullback to `Spec(O_K)` (or the correct residue
  number field after the base-extension reduction) with the
  metric fractional-ideal transport. The geometric identification
  remains a conditional hypothesis, not an independent proof.
- Prove source-normalized global pairing independence from the chosen
  local charts, moving presentation and field extension.

## Next backwards frontier

The next reverse step is the §1 **geometric input/context** used
by §2: original regular proper flat arithmetic surface, connected
semistable fibres, Cartier/Weil identification, generic-fibre
degree and residue extensions, and the exact source normalizations.
The clean stopping gate is to expose these only as PREDECESSOR
hypotheses, without inventing abstract proof-bearing structure
fields that already assert the §2 conclusion.

In parallel, independently typecheck the five §2 source files with
pinned Lean 4.28 and Mathlib, in narrow jobs <=280 s each, and run
`#print axioms` on the endpoints. Current execution environment
has no Lean/Lake executable and hosted Actions were not invoked.

The §2 reverse lemmas do NOT imply unconditional Faltings RR,
Noether, Hodge, or a completed intersection theory for the original
arithmetic surface.
