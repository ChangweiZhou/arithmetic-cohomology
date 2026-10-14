# Checked actual immersion ideal affine module

Focused producer and ordinary audit3 passed on 2026-10-14 under unchanged Lean 4.28 / Mathlib.

`immersionIdealSectionsIso` identifies sections on an actual open U of the existing immersionIdealSheaf (the categorical kernel of structureSheafMap) with the actual module of the native ring-map kernel RingHom.ker(i.app U). It uses evaluation preserving kernels and the pinned module categorical-kernel comparison.

`immersionIdealSectionsIso_inv_inclusion` proves that this comparison preserves the original immersionIdealInclusion: after the inverse comparison, its section map is exactly the native kernel subtype inclusion.

`immersionIdealSections_finitePresentation` proves the actual ideal section module finitely presented on an affine U of a locally Noetherian target. The affine coordinate ring is Noetherian, its actual ideal is finite as a submodule of the ring, and finite generation gives finite presentation. No hidden finite-presentation premise is supplied, and Noetherianity of one stalk alone is not used.

Producer SHA256 29accd1cf41840c098ab029f0e6132a6707a1980cad94c6824baead3df54e379; audit SHA256 56054bca7f5701c0ca0c841c819a6807a9456293cb30c5e372339e0b63c83589. Producer exit 0 (6.78s), audit exit 0 (5.28s), three reports using only propext, Classical.choice and Quot.sound. Genuine own-header imports and retained accepted source artifacts were hash-qualified. No whole-branch or CI claim.

This closes the exact affine-module/finite-presentation bridge for the original ideal sheaf, including its original inclusion. Next identify this same module's localization with the checked native component stalk kernel, spread its singleton basis to a principal neighborhood using pinned finite-presentation localization machinery, and construct the canonical sheaf restriction isomorphism. The complement's unit ideal, genuine rank-one frames, O(D+C) canonical inclusion, finite-field component cohomology/RR, volume-exact arithmetic chi and adjunction/global pairing remain open. Reuse accepted Mumford kernel/pushforward quasicoherence and existing PositiveTwist donors.
