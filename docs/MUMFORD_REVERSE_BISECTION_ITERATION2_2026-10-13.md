> **Integration update, 2026-10-13:** concurrent branch commit [`aff579f3`](https://github.com/ChangweiZhou/arithmetic-cohomology/commit/aff579f3ba411fb686bb34001c2e7c506737ef8d) landed after the initial baseline and before this iteration's first source commit. It extracts and reports focused Lean/axiom certification of the original fixed-index `OriginalS6ReferenceCoordinatesCore`. That is a **checked algebraic donor** for H13 and is NOT duplicated by the six new original norm files. The broad receiving modules and this iteration's G1.9 endpoint are **not thereby checked**. A narrow, **unexecuted** consumer `Verification/MumfordOriginalS6LocalNormAtlasAudit.lean` was committed for the new endpoint; no claimed receipt.

# Mumford reverse bisection — iteration 2 (2026-10-13)

Working branch: `codex/mumford-branch` in `ChangweiZhou/arithmetic-cohomology`. Start head `7cc55fc640b8d684bcc9ef23466d0a2c6959b127`.
No new branch, no main/DRR changes. **No Lean, Lake, Actions, or executed `#print axioms`**. GitHub source acceptance is not Lean kernel verification.

## Reverse conclusion-first dependency scan (5 → 4 → 3 → 2 → 1)

5. **Arithmetic DRR isometry/degree:** the original Quillen/Deligne comparison for the SAME Mumford section, including archimedean constants, is OPEN. The Noether defect ledger is already available conditionally.
4. **GAGA/Serre:** matching the original algebraic residue trace/H1 determinant with the literal oriented analytic integral and harmonic Quillen determinant remains OPEN. There are many existing analytic donors, not automatic closures.
3. **Global canonical Mumford 12/13:** one geometrically constructed original generic Mumford map, natural under choices, with its OWN finite vertical orders and fixed base unit, remains OPEN. `CriticalPathLocalGlobal` only consumes such orders.
2. **Original global norm/Deligne:** G1.10 cross-prime coherence and Dedekind descent of local finite-flat norm are OPEN, as is G1.11 intrinsic Deligne pairing/divisor-choice independence.
1. **Local original S6 norm plus intrinsic dualizing attachment:** after the prior H13 quadratic scalar source, this iteration authors the full G1.9 original-local-map atlas-independence SOURCE proof. Integral cotangent-complex/dualizing and unrelated-embedding comparison remain separate OPEN geometric tasks.

## Iteration 2 source amendments, strictly along original Q1/Q2/B maps

**A. Real whole-line fraction-field evaluation**

- `RequestProject/Mumford/OriginalS6CanonicalTensorFraction.lean` (first `6a755740`, focused amendment `ca542100`): builds actual `R`-linear `originalDualFractionLinear` and
  `originalTensorDualFraction I J d : I ⊗ Dual_R(J) →ₗ[R] K`.
- Defines its action on a true tensor: `x ⊗ f ↦ (x:K) * algebraMap(f(d))/(d:K)`.
- Derives invariance of the ENTIRE evaluation linear map under different nonzero generators of the SAME literal ideal, using `Submodule.mem_span_singleton` and the actual `R`-linearity of `f`. No external Mumford theorem or chosen norm map.

**B. Specialize to the SAME original S6 determinant ideals**

- `RequestProject/Mumford/OriginalS6ActualTensorFractionAtlas.lean` (first `1a09762e`, exported true original ideal abbrevs `82eed935`): `originalQ1Ideal`, `originalQ2Ideal`, `originalBIdeal` are exactly the pre-existing localized original `omegaDivisorQuotient`, `omegaSquaredDivisorQuotient`, and original `Γ(E,𝒪_E)` determinant fractional ideals.
- Two REAL `R_v`-linear maps `originalS6SourceTensorKCoordinate` and `originalS6TargetTensorKCoordinate` are constructed on **whole** source `Q2⊗Dual Q1` and target `Q1⊗Dual detB`.
- `originalS6SourceTensorKCoordinate_allAtlases` and `originalS6TargetTensorKCoordinate_allAtlases` use the actual original H0 principal-span generator proofs to give equality of WHOLE evaluation maps for arbitrary omega atlases a,b.

**C. Derive the map-level K-ratio from a genuine normalized generator**

- `RequestProject/Mumford/OriginalS6PositiveNormWholeKCoordinate.lean` (`229587c1`) proves a reusable **non-tautological** theorem for literal submodules of the SAME K: a true norm equivalence F that sends the actual positive source frame to the true target frame satisfies on *all* tensors
  `ev_target(F z) = (dP^2/(dT*dB))*ev_source(z)`.
- The proof reduces equality of REAL linear maps to the single true normalized tensor-dual generator using the already present `tensorDualSelf_linearMap_ext`. The hypothesis is only the original geometric generator identity, **not** the required full rational comparison or atlas equality.

**D. Attach the real original finite-flat Cartier norm to the actual fixed-ideal generator**

- `RequestProject/Mumford/OriginalS6ActualPositiveFrameNormalization.lean` (`fa51c17a`) constructs honest `R_v`-frames for original Q2, Q1 and B from the pre-existing literal principal ideals and their exact source-constructed deltaT/P/B generators.
- `originalS6HeightOnePositiveNorm_fixedFrameGenerator` uses the existing `originalS6HeightOnePositiveNorm_conjugacy` (geometric → actual original principal-ideal map) and the forced inverse-dual frame transport. The original norm—not a supplied generic F—sends that actual frame generator to its target with coefficient one.

**E. Exact entire-original-map K-coordinate square**

- `RequestProject/Mumford/OriginalS6ActualPositiveNormKCoordinate.lean` (first `1ad58446`, normalized rewrite repair `eae799db`) proves exact original Q2/P/B integral frame K-values and matches them with the true `originalQ1ActualGenerator`/`originalBActualGenerator` elements.
- Main source theorem `originalS6HeightOnePositiveNorm_wholeKCoordinate` supplies, for all `z` in the EXACT original S6 localized Q2/Q1:
  `originalS6TargetTensorKCoordinate(a) (originalS6HeightOnePositiveNormOnQuotients(a) z) = originalOmegaLocalPositiveNormScalar(a) * originalS6SourceTensorKCoordinate(a) z`.
- The map is the pre-existing G1.8 `originalS6HeightOnePositiveNormOnQuotients`; no `hSource`/`hTarget` premises.

**F. Injectivity and the full G1.9 atlas equality**

- `RequestProject/Mumford/OriginalS6ActualPositiveNormAtlasIndependence.lean` (first `0d550a3e`, explicit local fraction-field structure `3cf6650e`) proves a true cyclic-normal-form for `R⊗Dual_R R`, then injectivity of the canonical K-evaluation of two nonzero original principal fractional ideals. The only faithful-coordinate property is the canonical `IsFractionRing.injective R K`.
- The number-field height-one specialization `originalS6TargetTensorKCoordinate_injective` reuses the actual Q1/B frames.
- **Main new SOURCE theorem:**
  `originalS6HeightOnePositiveNorm_allAtlases C E a b v`:
  `originalS6HeightOnePositiveNormOnQuotients C E a v = originalS6HeightOnePositiveNormOnQuotients C E b v`
  as an equality of the WHOLE `R_v`-linear equivalences on the SAME original S6 Q2/Q1 and P/B ideal tensor lines.
- Proof chain: G1.8 true geometric norm→exact K-ratio for all inputs; actual source/target K evaluation atlas independence; H13 source `originalOmegaLocalPositiveNormScalar_allAtlases`; injectivity of actual original target evaluation. Unlike the historical H11 conditional consumer, the new theorem does **not** demand unproved `hSource` and `hTarget`.

## Status accounting (do not inflate)

| Leaf | State after iteration 2 | Reason |
|---|---|---|
| L1 prior H13 scalar defect | SOURCE | H13 is not necessarily fully kernel checked |
| L2 original entire tensor-dual K-coordinate, generator independence | AUTHORED SOURCE | six new modules/edits have not been Lean elaborated |
| L3 unconditional G1.9 fixed-original-S6 local norm atlas equality | AUTHORED SOURCE, **NOT CERTIFIED** | main `originalS6HeightOnePositiveNorm_allAtlases` must compile with transitive dependencies |
| L4 **cross-prime** generic norm compatibility | OPEN | `rho_v(a)` is independent of *atlas at v*, not yet proved independent of v. Need common K-generic original norm map |
| L5 global Dedekind norm descent / actual intrinsic Deligne pairing and Cartier presentation independence | OPEN | requires L4 plus local-global line maps and genuine divisor choice cocycles |
| L6 intrinsic cotangent-complex determinant/dualizing and different-embedding independence | OPEN | checked same-carrier omega comparison is insufficient |
| L7 canonical original Mumford-12/13 section and OWN vertical orders, base-unit normalization | OPEN | no target-shaped `MumfordIso` premise allowed |
| L8 original H0/H1 GAGA–Serre trace and determinant comparison | OPEN | oriented `2i`, signs, original geometry and analytic carrier |
| L9 same-map Quillen–Deligne metric and arithmetic Noether degree | OPEN | no free metric scalar |

**Important mathematical boundary:** even if G1.9 is certified, local K-ratios `rho_v` need not automatically agree for different primes. The NEXT immediate bisection is to construct a common actual original generic finite-flat norm and compare its restriction to every `v`, with a shared fixed original K-basis. This is different from atlas independence at fixed `v` and is necessary before a global Dedekind-line map can be constructed. Do not infer a global map by multiplying independent local ratios.

## Verification

The source files use no explicit `sorry`, `admit` or new `axiom` declarations; raw delimiter counts are balanced and imports form a directed chain. This is STATIC inspection only, not even a successful Lean parse. Required narrow checks in order:

```sh
lake env lean RequestProject/Mumford/OriginalS6CanonicalTensorFraction.lean
lake env lean RequestProject/Mumford/OriginalS6ActualTensorFractionAtlas.lean
lake env lean RequestProject/Mumford/OriginalS6PositiveNormWholeKCoordinate.lean
lake env lean RequestProject/Mumford/OriginalS6ActualPositiveFrameNormalization.lean
lake env lean RequestProject/Mumford/OriginalS6ActualPositiveNormKCoordinate.lean
lake env lean RequestProject/Mumford/OriginalS6ActualPositiveNormAtlasIndependence.lean
```

Then use an ordinary `#print axioms` audit on the new main G1.9 endpoint and inspect imported H11/H13 candidates. Broad facades and GitHub Actions should not be used as substitutes for narrow checks. **No new source theorem is counted as Lean checked in this report.**
