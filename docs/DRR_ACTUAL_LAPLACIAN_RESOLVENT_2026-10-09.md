# A genuine global Laplacian resolvent and finite holomorphic H0

The original closed global line Dolbeault operator now has a finite-dimensional kernel. The literal smooth kernel injects into it, so the independently defined Dolbeault H0 and intrinsic holomorphic-sheaf H0 are proved finite-dimensional over C. This uses the existing complex-linear comparison maps; no surjectivity from smooth sections onto the weak kernel is assumed.

Let J be the already-constructed compact inclusion from the actual Hilbert graph to integrated degree-zero L2. The new weak solution is J* f and its original-section value is Rf = J J* f. R is proved compact, positive, self-adjoint, injective and contractive. The graph-valued solution satisfies the exact variational equation against every genuine graph test, uniquely, with the proved energy identity.

Using Mathlib's existing unbounded LinearPMap adjoint, the consumer proves for every actual L2 input f that Rf is in dom(dbar), dbar(Rf) is in dom(dbar*), and

    dbar* dbar(Rf) = f - Rf.

It also proves uniqueness of this shifted equation and identifies the actual unbounded operator's range with the already-proved closed graph-derivative range. Thus this is an actual shifted Laplacian resolvent on the original integrated spaces, not an assumed abstract model.

## Further accepted reused analysis

The minimal compact self-adjoint spectral theorem is now ported and compiled on the existing Lean 4.28 toolchain, using the accepted Fredholm proof and the pinned complex C*-algebra spectral-radius theorem. It is extracted from Mathlib c55e6e786f49471c72fbddbec5415808896aec1e, the pin used by EllipticPDE ae5e3390b889404f64f1a308f4934c72c60556d9. Original source, copyright and Apache 2.0 attribution are retained. The application to the actual resolvent also passed: its actual eigenspaces have dense span, nonzero eigenspaces are finite-dimensional, its zero eigenspace is trivial, and its real eigenvalues lie in (0,1]. These are statements on the original integrated Hilbert space.

Conjugation also gives the exact compact-support energy identity for the complementary Wirtinger derivative. The accepted chart Rellich estimate transfers through that identity. The global weighted adjoint domain and regularity require additional work.

## Exact scope and remaining gaps

All geometric inputs remain the original number field, projective flat relative curve, complex embedding, smooth relative-dimension-one hypothesis, line module with actual finite frame partition P, positive smooth area density A and Hermitian coefficient metric H. No finite-kernel, compactness, closed-range, resolvent, finite-H0 or carrier-equivalence assumption is added. Dependence on these actual choices remains explicit.

Smooth regularity of the weak operator, finite-dimensional degree-one cokernel, full Hodge comparison, algebraic/analytic GAGA bijectivity, eigenvalue growth, zeta continuation and Quillen normalization remain unfinished. Finite analytic H0 is not GAGA surjectivity. This checkpoint does not assert full DRR or a canonical Arakelov normalization.

## Verification

Seven new producers passed ordinary focused Lean 4.28.0 checks with the existing pinned Mathlib. Existing accepted objects were reused, one compiler at a time, -j1 -M6500, 180 seconds per producer. No accepted-proof audits or full repository build ran. The adjacent JSON retains actual successful check results and logs. Main remains the user's canonical branch.
