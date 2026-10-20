# Summary of changes for run 6268c1ff-1aff-42fb-9302-149f6e560e46
Stage 1 is still not complete, and Corollary 3.12 and ABC are still unproved. In this run I finished the étale part of Gate A: the marked path now uses only constructed inputs and no full arithmetic bundle. The tempered part of Gate A is the precise open step.

**Setup.** The handoff installer reports nothing left to install: all 77 file hashes match, `weil-curves` points at the real package, and no pins changed. The Lean dependencies of the Gate A chain built with exit 0. The check covers 112 worker modules: the full import set of the new file, including the chart files `…DivisionChartMultiple` and `…DivisionChartOpenCriterion` and the formerly failing `ActualHolomorphicPrimeStrip`. All 112 compiled with exit 0, using the same flags as the existing chart check script, with no `sorry`. I ran targeted checks only, not a full default build.

**What is now proved** (files under `verification/source-faithful-restart/workers/`):
- **Residue S:** `OriginalPointResidue` is constructed at the exact evaluation point from the marked chart. The x/y coordinates keep their sign, local level = effLevel = ℓ, and the non-torsion condition comes from ℓ·P_j = muMinus ≠ 0.
- **Connectedness:** the native-to-division map is injective, the division ring stays a domain after base change to any field, and so Spec of the same native geometric ring is connected.
- **Constants and restriction:** the completion-compatible constant embedding and the restriction map from the étale group to G_K are built without the full bundle. Inertia descent and continuity are proved.
- **No surjectivity assumed:** the new file `hull-quotient/ActualThetaConstantRestrictionData.lean` holds only the embedding, restriction, pinning, continuity and the restriction identity. I generalised the existing path chain (`SourceArithmetic`, `ConstantCoverPath`, `…Comparison`, `…Application`, `MarkedPathWitness`, `MarkedPathExistence`, `GeometricConnected`) to this weaker data. Every earlier result still follows by applying it to `A.toConstantData`.
- **Main new result:** `shifts-she/ActualOriginalThetaConstructedMarkedPath.lean`. `exists_constructed_marked_path` gives, at the constructed residue, an all-cover geometric path with the fixed native constant pointing and the section square `restriction ∘ etaleDecomposition gamma = id`. It takes no residue, connectedness, path, pointing, square or bundle premise. `restriction_surjective_of_bad` then gets étale surjectivity from that section. The axiom audits print only `propext`, `Classical.choice`, `Quot.sound`.

Hashes, the command and log hashes are in `verification/source-faithful-restart/GATE_A_CONSTRUCTED_PATH_2026-10-20.json`; the scope note is the `.txt` file beside it. All work is committed and pushed. Both new results are in the Properties table as proved.

**What remains open in Gate A:** tempered arithmetic surjectivity, i.e. that `restriction ∘ tempToEtale` is onto G_K. The pinned tempered construction fixes its valuation ring V on the function-field closure by an arbitrary choice. The only available tool, `galoisToTempered`, acts only on automorphisms that preserve V. For some admissible choices of V their image in G_K may be a proper subgroup, so this is a real proof obligation, and density does not settle it. The full-G_K rational-point tempered action is not in the pinned sources. Until this is proved, the following stay blocked:
- the full `ArithmeticProjection` bundle and every consumer that takes it;
- the tempered basepoint transport;
- the native comparison square.

I did not advance Gates B–D, and I did not touch Gates E–F.