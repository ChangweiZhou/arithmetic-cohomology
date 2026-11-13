# Checked actual ideal module to native stalk localization

Focused producer and ordinary audit3 passed on 2026-10-14 under unchanged Lean 4.28 / Mathlib.

`affineIdealToNativeStalkKernel_isLocalizedModule` proves that the actual affine ring-map kernel localizes to the literal native closed-immersion stalkMap kernel. It uses the genuine surface germ algebra, actual affine-stalk localization, pinned localization of submodules, and the previously checked native kernel equality.

`immersionIdealSectionsToNativeStalkKernel_isLocalizedModule` precomposes with the checked section-module comparison to prove that the SAME actual immersionIdealSheaf section module localizes to that native stalk kernel.

`immersionIdealSectionsToNativeStalkKernel_inclusion` proves compatibility with the original immersionIdealInclusion and actual surface germ, so the construction preserves the maps as well as the modules. No added algebra, localization, regularity, domain or Cartier hypothesis is supplied; the canonical local structures are installed explicitly.

Producer SHA256 e2c835f1ad5ffbc34d5613b964b17616472cbeaa9f9393d216f8d0d37456c73f; audit SHA256 af3c69fdcd662522c5b7692c8a77a6347573bafd71170121bfc62771764be9d4. Producer exit 0 (6.95s), audit exit 0 (5.84s), three reports using only propext, Classical.choice and Quot.sound. Exact own-header imports and retained accepted source artifacts were hash-qualified. No whole-branch or CI claim.

The actual ideal section module is already finitely presented on the Noetherian affine chart. The explicit original regular integral model already supplies native nonzerodivisor generators. Next apply pinned finite-presentation basis spreading to THIS module, obtain a singleton basis on a principal neighborhood, and preserve the inclusion through the canonical sheaf restriction isomorphism. Genuine rank-one frames on the whole surface, including the complement unit ideal, canonical O(D+C) inclusion, finite-field component cohomology/RR, volume-exact arithmetic chi and adjunction/global pairing remain open. Reuse accepted kernel quasicoherence and PositiveTwist donors.
