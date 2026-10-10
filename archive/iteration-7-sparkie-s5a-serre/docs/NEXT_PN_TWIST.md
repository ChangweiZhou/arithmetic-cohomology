# Next proof iteration: actual twists on projective space

This is a specification for unproved work, not a completed theorem register.
The immediate exit condition is the standard-open section comparison described
below. General projective-curve cohomology finiteness remains open.

## Fixed geometry and conventions

Use `ArithCoh.Projective.space R N`, the actual Proj of the total-degree graded
polynomial ring in `N + 1` variables, and its actual standard opens. Retain the
actual structure morphism into `Spec R`; its induced base-ring action is the
one required on derived sheaf cohomology.

Let `S = R[X₀,…,X_N]`. Extend the grading to integer indices with zero negative
pieces. For each positive-degree homogeneous `f` and integer `n`, construct the
degree-n component `(S_f)_n` of homogeneous localization as a module over the
existing degree-zero localization `(S_f)_0`. The definition must describe actual
fractions or a proved equivalent algebraic construction. It must contain no
cohomology or global-finiteness assertions.

## Local construction obligations

1. Construct the module operations on `(S_f)_n` and prove degree compatibility
2. Construct the restriction maps to product-localizations and prove identity,
   composition and compatibility with the existing degree-zero ring maps
3. On `D₊(X_i)`, use the invertibility of `X_i` in localization to prove an actual
   rank-one free local frame for every integer n
4. On overlaps, prove the transition rule `e_j = (X_j/X_i)^n e_i`, using actual
   units for negative powers. Prove the triple-overlap cocycle identity
5. Glue into an actual sheaf of modules on the actual Proj scheme. One reusable
   route is graded-module sheafification; a shifted-free-module construction
   suffices for this iteration
6. Prove the natural section equivalence
   `Γ(D₊(f), PNTwist R N n) ≃ₗ[(S_f)_0] (S_f)_n`
   and its commutation with every standard restriction map
7. At N=1, prove an actual sheaf isomorphism with `P1Twist R n`, respecting the
   chosen frames, transition convention and base-ring action

Local presentations or a sheaf tensor may be used, but their gluing/comparison
laws must be proved. Pullback of a free sheaf alone does not construct O(n).
For a homogeneous f of degree greater than one, do not assume the twist has a
chosen free frame on that whole open merely because coordinate opens do.

## Regressions for this iteration

- n=0 recovers the structure sheaf through an actual module-sheaf isomorphism
- n=1 and n=-1 use mutually inverse transition units
- N=1 matches the existing O(0), O(-1), O(-2), O(2), O(-4) conventions
- The local equivalences are module-linear, not only bijections of sets
- Repeated restriction and triple-overlap diagrams commute
- No theorem assumes the desired local section equivalence as a structure field

## Subsequent route, not this iteration's completion claim

After the local comparison, F2 needs a real Čech-to-derived cohomology bridge in
all degrees used by the proof. Compute the twist complex by homogeneous Laurent
monomials, retain the upper-degree contribution, and prove the actual
cohomological-dimension bound. Existing degree-one/two affine calculations do
not by themselves provide arbitrary-degree affine acyclicity.

F3 then constructs finite twist generation for the actual coherent pushforward
of L under its projective closed embedding. Iterate finite partial presentations
only as far as the cohomological-dimension argument needs. Preserve finite
projective coefficient data instead of asserting an unjustified terminating
free resolution over a non-PID base.

Finally F1 follows by the actual base-ring-linear long exact sequences and
Noetherian submodule/quotient finiteness. The pushforward/cohomology comparison
for the closed immersion is another theorem to prove, not an implicit change of
what H¹ means.

Mathematical calibration: the Stacks Project's
[cohomology of projective space](https://stacks.math.columbia.edu/tag/01XS)
gives the classical all-degree computation. This reference guides the intended
statement; it is not a Lean dependency or an accepted external axiom.
