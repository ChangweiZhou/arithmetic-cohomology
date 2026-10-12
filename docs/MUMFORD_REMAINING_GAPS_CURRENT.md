# Mumford / DRR — current remaining gaps

**Last updated:** 2026-10-12 (America/New_York)  
**Branch:** `codex/mumford-branch`  
**Execution policy:** source-only iteration; no Lean compilation, Lake build, GitHub Actions, or new branch.  
**Verification standard:** A pushed Lean source file is **not** a proved theorem until kernel checked. Code presence / no `sorry` / a Picard-class identity do **not** certify the target geometric isomorphism.

**This file is the living gap register. Update it in EVERY subsequent Mumford iteration.**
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
| **G1.8** | **Identify local generic determinant coordinates with localization of ORIGINAL global S6 Q1/Q2 lattice** | **OPEN — NEXT PRIORITY** | Construct the canonical fraction-field equivalence `Frac(R_v) ≃ K` compatible with O_K, the tensor-cancellation equivalence on original B/P/T/H0, and prove local `detIdeal` equals localized `IntegralDeterminantData.lattice` with the SAME generic bases and orientation. |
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

**Checkpoint commits:** `1eed2de6`, `98f4942c`, `4832041c`, `9479b3ad`.  
**Verification:** GitHub commits and source inspection only. No Lean kernel run, no axiom audit.

## Decision for the next iteration

Concentrate on **G1.8** rather than adding parallel norm formalisms. Reuse:

- `originalOmegaH0ToLocalAlgebraSections` and its omega² analogue;
- `DRR.FractionFieldCanonicalLattice.genericTensorEquiv_canLattice`;
- `Mumford.DeterminantIdealScalarExtension.detIdeal_scalarExtension`;
- `Mumford.FiniteExteriorDeterminantLattice`;
- `Localization.AtPrime` fraction-field equivalences / `IsFractionRing` transport.

Prove the exact integral lattice/source identity under the fixed ORIGINAL global S6 generic determinant bases. Only then attempt G1.9 gluing. Do **not** claim G1.10/Deligne/Mumford-13 completed in advance.

## Historical audit

See `docs/MUMFORD_TAKEOVER_CRITICAL_PATH_2026-10-12.md` (sections 1–10, with all previous candidate commits and corrected dependency inventories).
