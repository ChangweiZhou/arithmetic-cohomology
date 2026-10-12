# Mumford / DRR — current remaining gaps

**Last updated:** 2026-10-12 (America/New_York)  
**Branch:** `codex/mumford-branch`  
**Execution policy:** source-only iteration; no Lean compilation, Lake build, GitHub Actions, or new branch.  
**Verification standard:** A pushed Lean source file is **not** a proved theorem until kernel checked. Code presence / no `sorry` / a Picard-class identity do **not** certify the target geometric isomorphism.

**This file is the living gap register. Update it in EVERY subsequent Mumford iteration.**

**Latest checkpoint:** 2026-10-12, G1.7 local free/multiplication/positive-norm sources staged; G1.8 fraction-field, original generic H0 transport **and literal generator normalization** staged, but local/global integral determinant ideal equality remains open.
Keep `docs/MUMFORD_TAKEOVER_CRITICAL_PATH_2026-10-12.md` as the chronological detailed history; this file is the concise CURRENT frontier. Mark a gap closed only after establishing the actual requested mathematical map with its intended normalization, and distinguish authored candidates from successful kernel validation.

## Gap table

| ID | Required original mathematical endpoint | Status as of this iteration | Exact outstanding work |
|---|---|---|---|
| G1.1 | Original nonacyclic S6 canonical Cartier insertion ratio `lambda(O) ⊗ lambda(omega²)^vee → Q2^vee ⊗ Q1` | Existing map; new source-level atlas attachment | Verify all new adapter declarations in kernel; preserve torsion, order of factors, and integral sign. |
| G1.2 | Same-cover actual `P ⊗_B P → T` naturality for original omega and omega² | Source candidates staged | Kernel verification; equality with true sheaf-level multiplication and map-level overlap, not only scalar cocycles. |
| G1.3 | Different-cover comparison on real omega affine atlases | Source candidates staged | Kernel verification of genuine common refinement, exact outer-arrow multiplication naturality, and coherent two-atlas maps. |
| G1.4 | Original S6 global determinant cover/model independence | Existing native transport recovered; original `omega,omega²` adapters staged | Kernel verification of new adapters; guarantee the original S6 anchor/ordered/sign convention matches each actual determinant map. |
| G1.5 | Positive local norm `det(T) ⊗ det(P)^vee ≃ det(P) ⊗ det(B)^vee` | Local R-linear exterior/determinant-ideal maps authored | Kernel verification; ensure all basis, dual and frame naturality, including rank and scalar factors. |
| G1.6 | Actual global original divisor modules B,P,T finite projective over O_K | Source candidates staged | Kernel verification; check original H0-to-chart projectivity and both genuine geometric multiplication/module actions. |
| G1.7 | **Actual height-one localized geometry and local norm**: B_v,P_v,T_v finite free, true B_v-linear m_v, local positive S6 determinant ideal map | **New source candidates this iteration** | Kernel verification; verify local-algebra tensor/base change, `extendedInsertion` pure-tensor normalization and localization ring typeclass assumptions. |
| **G1.8** | **Identify local generic determinant coordinates with localization of ORIGINAL global S6 Q1/Q2 lattice** | **PARTIAL SOURCE CANDIDATES — NEXT PRIORITY** | Original `O_K`-compatible `Frac(R_v) ≃ K`, generic tensor cancellation, genuine original S6 omega/omega² H0-space comparisons **and the exact image of every original `1 ⊗ h` generator** are now authored. **Still prove the top-exterior determinant/basis transport and equality with localization of the GLOBAL ORIGINAL Q1/Q2 `IntegralDeterminantData.lattice`, including exact scalar/sign.** |
| G1.9 | Independence and gluing of height-one positive norm maps | OPEN | Derive localization/change-of-atlas naturality as equality of the actual maps, including frame changes and refinement. Prove local maps glue globally with no ad hoc scalars and correct dual/evaluation signs. |
| G1.10 | Original global line equivalence `Q2 ⊗ Q1^vee ≃ N_{E/S}(omega|E)` | OPEN | Construct an actual integral map as global descent of G1.8–9; mere equality of Picard classes/Steinitz classes is inadequate. |
| G1.11 | Intrinsic global Deligne pairing and presentation independence | OPEN | Identify SAME normalized norm line with original Deligne pairing; prove independence of effective canonical divisor E, base change, and geometric transition choices. |
| **G2.1** | **Non-tautological generic Mumford exponent-13 isomorphism / section** | **OPEN** | Produce from original determinant complexes (not a placeholder line or formal Picard identity); prove functoriality and exact scalar normalization. |
| G2.2 | Orders of SAME Mumford section at every vertical bad fibre | OPEN | Local nodal/discriminant calculations must be attached to actual global section, including all signs and multiplicities. |
| G2.3 | Integral corrected global Mumford isomorphism | OPEN | Use exact G2.2 orders and local-to-global line construction; distinguish corrected global line from generic equality. |
| G3.1 | Original Quillen vs Deligne metric normalization | OPEN | Compare actual cohomology/trace, analytic torsion, and same canonical section; no arbitrary isometry factor. |
| G3.2 | Arithmetic-degree identity / full DRR | OPEN | Obtain from G1/G2/G3.1, not a Picard-only or formal-degree surrogate. |

## Changes in iteration 2026-10-12, checkpoint H1

**New files (uncompiled source candidates):**

- `RequestProject/Mumford/OriginalS6DivisorHeightOneLocalModules.lean`
  - derives `Module.Finite / Module.Projective / Module.Free` and genuine local finite bases of B_v, P_v, T_v at every actual height-one prime of `O_K`;
  - base-changes the ORIGINAL S6 divisor H0-to-chart-section equivalences.
- `RequestProject/Mumford/OriginalS6DivisorHeightOneMultiplication.lean`
  - constructs the actual B_v-algebra module extensions `P'_v=B_v ⊗_B P`, `T'_v=B_v ⊗_B T`;
  - obtains the real B_v-linear m_v using the EXISTING `DRR.PairingMaps.extendedInsertion` and its exact pure-tensor formula;
  - applies the native positive local norm exterior map to this m_v;
  - compares the local S6 H0 sections with P'_v and T'_v using the earlier `algebraModuleBaseChange`.
- `RequestProject/Mumford/OriginalS6DivisorHeightOnePositiveNorm.lean`
  - derives a B_v-frame of P'_v from invertibility, and aligned R_v-bases of B_v, P'_v, T'_v via actual multiplication;
  - forms their genuine `Frac(R_v)` reference bases and constructs the positive local ratio in native S6 `IntegralDeterminantData` coordinates;
  - the local ratio is NOT yet identified with the localization of global Q1,Q2.
- `RequestProject/Mumford/OriginalS6DivisorHeightOneFractionField.lean`
  - constructs the **original base-compatible** field equivalence `Frac((O_K)_v) ≃ₐ[O_K] K` from Mathlib's fraction-ring localization universality; proves its normalization on `O_K).
- `RequestProject/Mumford/OriginalS6DivisorHeightOneGenericTensor.lean`
  - constructs the actual `O_K`-linear generic tensor cancellation from `Frac(R_v) ⊗_(R_v) (R_v ⊗_(O_K) M)` to `K ⊗_(O_K) M`, normalized on original generators;
  - specializes it to `omega` and `omega²` ORIGINAL S6 divisor H0 modules and composes with genuine `H0ToLocalAlgebraSections` to identify the local coefficient generic fibres with those exact original S6 generic H0 spaces (NOT yet equality of determinant ideals).
- `RequestProject/Mumford/OriginalS6DivisorHeightOneH0Generators.lean`
  - proves on each **literal original S6 omega and omega² quotient H0 generator** that local coefficient-field transport maps `1 ⊗ e_v(1 ⊗ h)` back to the **same** original `1 ⊗ h`, with no chosen scalar or H0 basis;
  - does not yet prove the full span/local determinant ideal comparison.

**Checkpoint commits:** `1eed2de6`, `98f4942c`, `4832041c`, `9479b3ad`, `decf0cd3`, `aeed8e2f`, `01f4c6b0`.  
**Verification:** GitHub commits and source inspection only. No Lean kernel run, no axiom audit.

## Decision for the next iteration

Concentrate on the **remaining determinant/basis portion of G1.8**, rather than adding parallel norm formalisms. The field and H0 generic tensor maps now have source candidates. Reuse:

- `originalOmegaLocalCoeffGenericToS6H0` and its omega² analogue from the new generic tensor module;
- `originalHeightOneFractionEquiv`, normalized on O_K;
- `DRR.FractionFieldCanonicalLattice.genericTensorEquiv_canLattice` for the EXACT original canonical-module lattice transport;
- `Mumford.DeterminantIdealScalarExtension.detIdeal_scalarExtension` and `FiniteExteriorDeterminantLattice` to compute actual determinant generators;
- the global `originalOmegaQuotientChartData` and `originalOmegaSquaredQuotientChartData` **fixed original generic bases**, not auxiliary `Frac(R_v)` frames.

Prove equality of the local determinant ideals with the LOCALIZATION of the literal global S6 Q1/Q2 lattices, under the induced determinant of THESE concrete generic-space maps, with scalar and graded signs fixed. Then tackle G1.9 actual-map descent.

No new-source declaration is yet kernel-certified at the user's direction. Do **not** claim G1.10/Deligne/Mumford-13 completed in advance.

## Historical audit

See `docs/MUMFORD_TAKEOVER_CRITICAL_PATH_2026-10-12.md` (sections 1–10, with all previous candidate commits and corrected dependency inventories).


## Verification and gap movement in this iteration

This iteration created six source modules and one focused correction:
`OriginalS6DivisorHeightOneLocalModules`,
`OriginalS6DivisorHeightOneMultiplication`,
`OriginalS6DivisorHeightOnePositiveNorm`,
`OriginalS6DivisorHeightOneFractionField`,
`OriginalS6DivisorHeightOneGenericTensor`,
`OriginalS6DivisorHeightOneH0Generators` (source correction `9479b3ad`).

**Moved forward:** G1.7 (real local modules, aligned bases, localized original multiplication and local S6-style norm map), G1.8 (canonical original K/local fraction-field equivalence, actual omega/omega² S6 H0 generic tensor comparisons and **literal original generator-normalization identities**).

**Still BLOCKING Gate I:** the specific **top-exterior and determinant-ideal span equality under the original chosen generic bases** G1.8, local map/refinement coherence G1.9, global integral map G1.10, Deligne pairing/presentation independence G1.11.

**No claimed proof closure:** G1.7/G1.8 modules are uncompiled source candidates; G1.8 is NOT complete. DRR/Mumford global G2/G3 remain untouched.
