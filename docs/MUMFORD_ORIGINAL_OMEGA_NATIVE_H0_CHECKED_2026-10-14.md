# Original omega and omega-square native Cartier H0 checked

Focused validation completed 2026-10-14 at 21:35:32 UTC, against the preceding constructed adjunction milestone `a6bbf0316ee9b6244ec67fcabf0cf8a600e3f20c`.

## Exact result

`RequestProject/DRR/OriginalOmegaCarriersCore.lean` preserves the exact original declaration bodies and namespaces of `CurveLine`, `omegaLine`, `omegaSquaredSheaf`, and `omegaSquared_locallyRankOne`. The line is the actual constructed `omegaAdj C`; the square is its actual sheaf tensor square. The literal pullback to the original Cartier divisor `E.D` is used throughout.

`RequestProject/Mumford/OriginalOmegaNativeH0Core.lean` proves invertibility of those literal restriction-section modules over `B = Γ(E.D, ⊤)`, with the original structural algebra action. It also proves finiteness and projectivity over the ring of integers of the literal native `HR (baseHom (E.ι ≫ C.f)) L 0` for both restrictions. The checked native Cartier-line donor supplies these results, with no assumed finite H0, global basis, replacement carrier, or chosen desired comparison map.

## Validation

Both producers passed genuine own-header qualification and exact focused compilation. Source SHA256 values:

- Carrier: `8cc721af533fbce28254a2c0c527718c66c7d20104852279ae103ba83881b493`
- Native receiver: `8ac1fdb16ec0edb6a4334e56b63cd20acc1fa8bcefea24a88199c5ec6f095c4f`
- Ordinary audit: `31370f098af87b837a1732fb548cb05de939abca15b93f7a1d5da1aad772c96a`

The ordinary `Verification/MumfordOriginalOmegaNativeH0Audit.lean` passed all nine reports using only `propext`, `Classical.choice`, and `Quot.sound`. The bound gate is `a6f83a985b9ab60909ad61d9cfa7f253ef726b3c3a3bb775d20a2dee35d18f8d`; round receipt SHA256 is `502ec648323cd6a2a5ba9b7cfcd394b6b6a32a8e23cae10624499af2b72f8dbc`. Each call was capped at 180 seconds and 6500 MiB. No whole-branch or CI success is asserted. Stale lifecycle prose was removed before these final source-bound checks; all mathematical declaration bodies were preserved. The preceding successful source bytes, receipts, logs and artifact bytes remain archived.

## Atomic compatibility move

The accompanying broad `DRR/HorizontalIteration/Geometry.lean`, `DRR/HorizontalIteration/RelativeRR.lean`, and `DRR/MumfordCanonicalDivisorCrossEffect.lean` files are explicitly labeled uncompiled compatibility facades. They preserve original imports and unmoved declarations, import the checked carrier core, and remove only the exact declarations moved into that core. The facades have not been compiled. They accompany the new core atomically to avoid duplicate original declarations; their inclusion does not validate their other imports or theorems.

## Still open

Attach the genuine original H0-to-chart P/T equivalences, the actual B-actions and B-balanced multiplication, then localize the exact finite projective carriers for norm/determinant comparisons. Constructed adjunction invertibility and this native H0 specialization do not identify an intrinsic dualizing sheaf or prove embedding independence. Global norm/descent, canonical Mumford-13 normalization, GAGA and metric comparisons remain open in the authoritative gap list.
