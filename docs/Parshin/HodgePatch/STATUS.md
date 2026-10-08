# Iteration VII: quartic residue patches and actual integral Gram control

The source is `genus3_seventh_iteration_bundle.zip` (2026-10-08). This package selects the reusable analytic/algebraic argument. Floating-point quadrature and numerical values of the Arakelov self-intersection are not formalized or used as proof inputs.

## Proved from the functions and equations

- `GramIntegral.lean`: expansion, integrability and Andréief's identity for an arbitrary finite family of complex functions on a sigma-finite measure space. Pairwise integrability is the analytic hypothesis; neither Andréief nor the product-integral factorization is assumed. The finite-measure patch theorem derives a determinant lower bound by restricting its nonnegative product-space density.
- `QuarticContraction.lean`: explicit quartic coefficient majorants give a unique root in a specified closed complex disc by Banach's theorem. The same majorants prove nonvanishing of the full derivative. No root-existence hypothesis is introduced.
- `C3Estimates.lean`: the center root is produced by the intermediate value theorem in `(21/25,43/50)`. Taylor expansions and coordinate determinant separation are proved from the actual polynomial.
- `C3Branches.lean`: unique roots in the prescribed closed discs above `i`, `-i`, and `0`; uniform derivative bounds `<5`, `<5`, `<34`; derivative nonvanishing everywhere in those coordinate regions. This replaces the report's Rouché invocation for pointwise root construction with a proved contraction argument.
- `C3Residues.lean`: the actual residue evaluation determinant is computed with its sign and denominators, then bounded below by `1/680`. A measurable coordinate patch is constructed and its generic determinant hypothesis is discharged by the actual quartic estimates.
- `C3Arithmetic.lean`: the exact integer budget and the standard-input Noether/Wilms consumer are proved. The finite node integer is a proposed input, not a geometric discriminant producer.

## A shorter sufficient bound

Let `L = 2187/184960000000000` and `N = 3493052454045453575247500`.
The report restricts Andréief to all six permutations of the three discs and gets `det G > L`. The formal consumer only needs one ordered patch product. Its weaker bound `det G >= L/6` still satisfies the kernel-checked inequality

```
2^90 < N^4 * (L/6)^6.
```

The resulting theorem proves `W < 3D` under the explicitly listed metric, finite-mass, Noether and Wilms identifications. Only `log N <= D` is required; equality is unnecessary. The weaker logarithmic margin is approximately `1.95222`, versus `12.70278` with all six products. These decimals are explanatory diagnostics, not proof inputs.

`c3_coordinateGram_lower` requires pairwise integrability for an actual measure and a lower bound on the measure of the coordinate patch product. It does **not** assume the Gram determinant lower bound or the residue determinant separation. Its area hypothesis is an unimplemented geometric/measure identification, not a proved statement about a compact curve.

## Remaining bridges and standard inputs

The package does not yet:

1. Construct the compact smooth complex curve or a holomorphic atlas. Uniform unique algebraic roots and nonzero partial derivatives are proved; their assembly into holomorphic branch charts and measure-preserving integration charts is still needed.
2. Identify the compact curve's Hodge pairing with these actual coefficient integrals, or prove the patch area bound in that pairing. In particular, an arbitrary finite measure on the affine coordinate space is not asserted to be the Hodge measure.
3. Construct the stable integral model/crepant resolution, certify all required finite node contributions, or prove the integral adjunction basis has index one. The proposed `N` must be recognized through that geometry; earlier CAS output is not a Lean proof input.
4. Prove arithmetic Noether or Wilms' universal delta lower bound. They remain visible theorem arguments, consistent with the authorized standard-input strategy.
5. Evaluate the exact numerical `W`, prove the sharper six-product bound, or establish a uniform genus-three BMY theorem.

The numerical report's claim that balanced root-summed base integrands are smooth at branch points is not used: cancellation of divergence alone does not imply smoothness after pushforward to the base.

## Verification

See `VERIFICATION.json`, `KERNEL_AUDIT.log` and the build logs for the exact frozen source/compiler hashes, declaration counts and build scopes. The exhaustive audit checks every declaration originating in the six implementation modules and allows only `propext`, `Classical.choice`, `Quot.sound` transitively. No numerical integration certificate is trusted by the kernel.

Verified on 2026-10-08 against published HEAD `9e5ea5a3ca0d34e860b73305c9706735f0ab3176` plus the new HodgePatch sources: focused Lake gate **3,121 jobs**, **83 kernel-checked declarations** across six implementation modules; full repository `lake build` **9,746 jobs**, **1,720 Lean source hashes unchanged**. Local proof, configuration and compiler-chain hashes also remained unchanged. The selected declaration audit permits exactly the three standard logical axioms. This receipt records the frozen pre-publication snapshot; subsequent disjoint work requires its own validation.
