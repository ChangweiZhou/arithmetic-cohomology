# Checked actual ordered relative Čech chain comparison

This capsule continues the actual rectangle comparison at commit `db2b79a90ebc5cfb010172941a413ce642e2feff`. It constructs a chain isomorphism, not a supplied relative cohomology model.

## Mathematical content

For `f : X → Spec R`, `g : Y → Spec R`, a finite ordered open-intersection system on `X` with every nonempty intersection affine, and a module `E` whose restrictions to those intersections are quasicoherent, the comparison identifies the standard scalar extension of the original curve Čech complex with the Čech complex of original sections of `p*E` on the literal rectangles `p⁻¹(U_I) ∩ π⁻¹(V)`, for affine `V`.

- The degree `q` term uses subsets of cardinality `q+1`. The empty intersection is never treated as affine or included in the tensor equivalence.
- The differential is the existing alternating nonempty-subset differential. Its compatibility is proved using actual section restrictions and the prior rectangle restriction square.
- The target scalar action is the original projection-ring action. Pure tensors are normalized to the original global pullback-adjunction unit, not arbitrary chartwise identifications.
- Base-open restriction is the actual additive section map. Its scalar law is semilinear over structure-sheaf restriction, and its identity, composition, differential compatibility and comparison square are proved.
- The ordered specialization constructs its finite affine cover from the original canonical projective embedding. Rectangle singletons cover the full inverse image of `V`; each nonempty finite intersection is affine. Quasicoherence is derived from `LocallyRankOne E`.
- The ordered endpoint quantifies over every `r : ℕ`, including `r=0`, repeated points and collision loci. No distinctness or cohomology-vanishing premise is added.

## Files and verification

Seven mathematical source modules and four full declaration/axiom audit programs are included. Two source modules are import-only compatibility adaptations of existing `SystemComplex` and `ConcentratedTerms`; their declaration bodies are unchanged. These adaptations are compiled, not labeled as uncompiled placeholders.

`ACCEPTANCE.json` records exact source hashes, accepted bounded producer/audit receipts, declaration counts, warning boundaries and remaining scope. `audit/DECLARATIONS.json` and the raw audit logs cover every module-owned declaration, including generated declarations and private helpers. Generated declarations are not counted as separate mathematical advances.

`provenance/PREREQUISITE_SOURCE_BINDING.json` gives exact commit-pinned source URLs and raw Git blob hashes for all 156 existing dependencies (155 project modules and the prior rectangle module), plus the original sources and import changes for the two compatibility adapters. All old sources remain byte-for-byte unchanged on the existing branch. No denied historical source, rejected producer capture, compiled artifact, secret or unfinished candidate is included.

The compiler is Lean 4.28.0 with the already qualified mathlib environment. Each compiler command is individually bounded by 180 seconds, one worker, 6500 MB, 200000 heartbeats and 20000 synthesis heartbeats, with a 5 GiB free-disk floor. `run_one.py` records the commands; `compile-environment.json` identifies the qualified search paths. The exact prior artifact context is recorded separately rather than pretending this capsule is a new full-project rebuild.

## Not proved here

This is a genuine local chain-level milestone, not the Faltings arithmetic Riemann–Roch theorem. Čech acyclicity and its comparison with actual sheaf/derived cohomology, cycle-boundary scalar extension and sheaf descent remain to be assembled. Finite cover length is not finite-dimensionality or perfectness of terms, nor a proof that all higher cohomology vanishes.

The moving quotient's actual derived evaluation map and its overlap homotopies must be retained. An `Ext¹` component may survive globally: one cannot cone only `H⁰` evaluation and append a constant `H¹` summand, or globalize arbitrary pointwise isomorphisms. Finite relative models, determinant descent, negative-theta/rigidification and metric/arithmetic-degree comparisons remain open. The degreewise affine-open restriction equations are not yet packaged as a variable-ring categorical natural isomorphism.
