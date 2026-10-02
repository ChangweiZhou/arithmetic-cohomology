# S3B: constructive finite twist generation and partial resolutions

Status: S3B constructive mathematics through TP6 and canonical R-linear exact-sequence packaging is implemented and focused-checked. The final arithmetic-curve wrapper passed at 2026-10-02 07:44:06 UTC. Full build, broad regressions, forbidden-source scan, and endpoint axiom audits remain deferred by the user's updated order.

## Scope and canonical inputs

This branch is stacked on S3A mathematical checkpoint `48d93f221c6861b29c05a36b4bd8fa7751bb9f00`, using the existing actual projective space, standard coordinate opens, structure map and `PNTwist`. It does not introduce another projective space or twisting line bundle. All new constructions use actual scheme module sheaves, section maps, kernels and categorical sums. Aristotle's F2 is not assumed or duplicated.

## Constructed mathematical content

- **TP1 local finite generators:** `StandardGenerators` derives finite raw section modules on every canonical standard affine chart from actual sheaf finite presentation. It then chooses finite generating families. Finiteness is proved, not an input field.
- **TP2 denominator clearing:** `ProjectiveDenominators` proves compatible twisted coefficients from actual affine localization, finite coordinate covering, and two finite maxima (extension powers and annihilation of overlap differences). `ProjectiveExtension.projective_exists_twist_map` constructs an actual `PNTwist(-m) → F` extending a chosen local section, and its eventual version proves every sufficiently large degree works. `ProjectiveGlobalGeneration.projective_exists_twisted_global_section` supplies the literal actual `F(m)` global-section formulation.
- **TP3 common twist/global generation:** `FiniteTwistedCoefficients` constructs a common degree and an explicitly finite coefficient family spanning every chart. `TwistedModule` implements actual `F(m)` by sheaf gluing using the existing canonical coordinate cocycle and proves its chart comparisons. `ProjectiveGlobalGeneration.projective_exists_finite_global_generation` constructs actual global sections and a genuine epimorphism from the free module sheaf onto `F(m)`.
- **TP4 actual finite-twist presentation:** `FiniteTwistSums` uses the actual categorical coproduct of canonical twists, proves chart restrictions are genuinely free, and derives QC/FP. The section-span and affine-cover criteria prove actual epimorphy. `FinitePresentationConstruction.finiteTwistPresentation` constructs the finite sum, degree, map and epi proof for every actual FP sheaf. The output record is never an assumed resolution or generating-twist hypothesis.
- **TP5 actual kernels:** `KernelClosure` proves quasicoherence of actual kernels, and finite presentation over locally Noetherian schemes when the source is FP and target QC. The proof uses actual affine module kernels and finite presentations. `ProjectiveKernels` specializes this to actual finite sums of canonical twists; epimorphy is not needed for the closure statement.
- **TP6 and exact-sequence packaging:** `KernelSequences` uses Mathlib's actual kernel short exact sequence and actual Ext covariant sequence. `FiniteTwistResolution.finiteTwistResolution` constructs an actual `ComposableArrows` exact partial complex for every finite depth d, with actual finite sums of canonical twists and finitely presented successive kernels. `KernelLinearSequences` and `ResolutionLinearSequences` prove the canonical R-linearity of induced and connecting maps, package exact sequences in `ModuleCat R`, and identify the underlying sequence with Mathlib's actual Ext sequence. No terminating free resolution is claimed.

## Arithmetic specialization

Checked `ArithmeticPresentation` constructs the actual first finite-twist presentation of `i_*L` for `ProjectiveFlatRelativeCurve K` and pointwise local rank-one frames. It obtains FP from S3A geometry rather than assuming it, and proves the actual next kernel is FP. `ArithmeticTwistResolution.arithmeticCurveFiniteTwistResolution` specializes the constructed exact partial complex to every finite depth for the actual arithmetic-curve pushforward, deriving finite presentation from S3A. Its canonical R-linear cohomology rows are exact. The final source SHA256 is `540bebcba34f33bc735258c0ce7e4af661a6db6a5fec20bfeebe21fa67aa4990`.

The construction selects finite free generating families for presentations; it does not identify a nonfree finite-projective coefficient module with a free module or choose a basis of such a module. The requested general finite-projective coefficient comparison remains explicit remaining work during F2 integration, not a substituted axiom or headline hypothesis. Thus this report records completion of the constructive TP1-TP6 core, not satisfaction of every S3B acceptance requirement.

## Evidence and acceptance timing

Successful focused receipts under `verification/focused-runs/receipts/` record exact source/dependency and promoted artifact hashes. Failed attempts remain separate. An autogenerated local-instance import collision was repaired solely by assigning unique declaration names; the old exact source and all earlier receipts were preserved.

Broad checks are deferred: complete the requested S3B mathematics, semantically integrate the newest supplied Aristotle archive with canonical definitions and history preserved, then run the full repository build, source scan, endpoint audits and requested regressions. Neither focused success nor this report is a claim of a fresh full-repository build.
