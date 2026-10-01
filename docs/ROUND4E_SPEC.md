# Round 4E target: geometric finiteness on projective flat curves

## Principal target

Let `K` be an actual number field and `f : X → Spec (𝓞 K)` an actual projective
flat relative curve. For an invertible sheaf `L`, prove finiteness of the actual
derived sheaf cohomology modules `H⁰(X,L)` and `H¹(X,L)` over `𝓞 K`.
The principal theorem must not take those finiteness statements as hypotheses.

The canonical base-ring action must be retained. A local finite-presentation or
finite-type affine-tilde condition may define coherence; no definition or
structure may include cohomology finiteness as a field.

## Required geometric route

- **F2:** actual sheaf-cohomology calculations for twists on projective space,
  including the `P¹` regression against existing results
- **F3:** existence of the required finite twist presentation/resolution for the
  relevant sheaf or its closed-immersion pushforward. Such data must be proved
  to exist, not supplied as a theorem input
- **F1:** deduce finite cohomology through actual derived sheaf-cohomology exact
  sequences and Noetherian finiteness for submodules and quotients
- Construct the geometric model and arithmetic cohomology, then specialize
  Round 4D codifferent duality with the F1 finiteness hypotheses discharged

General relative duality may remain a later obligation. Finiteness alone does
not complete all of Stage I or construct DRR metric/determinant inputs.

## Dimension-shifting constraint

For a presentation `0 → K₁ → E₀ → F → 0`, finiteness of `H¹(F)` depends on
`H²(K₁)` in the long exact sequence. Repeating the argument shifts into higher
syzygies. Thus, for an embedding into arbitrary `Pᴺ`, calculating only `H⁰/H¹`
of twists is not sufficient by itself. The implementation must prove the
higher-degree twist finiteness and cohomological-dimension facts actually used,
or provide another complete derived-resolution argument.

Over a non-PID base, a terminating resolution with only free coefficient modules
must not be assumed. Finite partial resolutions with coherent syzygies and the
necessary upper-degree vanishing are a possible route; finite projective
coefficient modules must be retained where required.

## Completion standard

A conditional finite-model theorem is not F1. If a genuine missing geometric
ingredient blocks the proof, record the maximal theorem actually established
and one exact next dependency. Never introduce an axiom, replace the actual
cohomology with a custom Čech definition, or rename an input as a conclusion.
