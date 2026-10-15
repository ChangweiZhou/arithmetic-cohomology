# Original height-one modules and H0 scalar extension checked

Focused validation completed 2026-10-14 at 22:19:14 UTC, following `f60986b9b485b0e1ea70c913bc76aa3e9f7827e4`.

The actual original Cartier algebra B and omega coefficient modules P and T are localized at each actual height-one prime v of O_K. The resulting R_v-modules R_v tensor B, R_v tensor P and R_v tensor T are finite free, derived from their checked global finite projectivity and the local-ring finite-flat freeness theorem. No local basis or local freeness is supplied as a hypothesis.

The source constructs noncomputable Fin-indexed bases and the literal base changes of the checked original native H0-to-chart maps. These bases are chosen, not canonical. No basis-independent determinant normalization follows merely from their existence.

## Exact acceptance

`OriginalOmegaHeightOneModulesCore.lean` SHA256 `a5855438c8d6cad3dd89352f3cf63e42d19d92244a352e9154d254be2660338a` passed at 22:18:46 UTC. The original finite/free/base-change proof bodies are retained; the intended C/E/atlas parameters on the local-ring abbreviation are explicit, preserving its identical Localization.AtPrime body and original call interface. The exact defining HeightOneSpectrum module is imported directly.

`MumfordOriginalOmegaHeightOneModulesAudit.lean` SHA256 `695d43250733408aadccf6320f447c036483dcdc221724c9407aba7abf0901b9` passed all eight reports at 22:19:14 UTC with only `propext`, `Classical.choice`, and `Quot.sound`. Binding SHA256 `b6e57ff9b24506c2c0c0dbe72fdcc5f8ac7225630370154098a9c8a38b54583f`; round receipt `461906e8b607e6098a0b9abf38ba17c68e936387081e1e81b5aaf77b696722c7`. Each target had genuine own-header/import qualification; each compiler call was capped at 180 seconds and 6500 MiB. The earlier missing-import failure is preserved and is not acceptance. No whole-branch or CI success is asserted.

The original `OriginalS6DivisorHeightOneLocalModules.lean` remains an explicitly labeled uncompiled compatibility facade, retaining its original imports and re-exporting the moved declarations. It is published atomically with the checked core to avoid duplicate names; its broad import chain is not certified.

## Remaining actual join

Construct the literal B_v-module action and scalar extension of the existing B-balanced multiplication. Identify B_v tensor_B P/T with these same localized R_v tensor_R P/T carriers and preserve the actual pure-tensor/H0 formulas. Then attach the original local positive norm/exterior maps to the exact original S6 determinant ideals, proving basis and atlas independence rather than assuming them. Native multiplication transport, global descent, intrinsic duality/embedding independence and the global Mumford/metric endpoints remain open.
