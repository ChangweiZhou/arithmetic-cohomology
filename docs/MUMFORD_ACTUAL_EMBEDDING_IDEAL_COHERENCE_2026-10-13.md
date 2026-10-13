# Actual closed-immersion ideal coherence checkpoint

The literal embedding ideal immersionIdealSheaf is now proved quasicoherent for any closed immersion. Its structure-module, direct-image and kernel quasicoherence inputs are derived in the proof. No quasicoherence of the desired ideal, finite atlas, Noetherian condition or supplied exactness conclusion is required.

ClosedImmersionPushforwardQuasicoherentCore constructs actual affine presentations of the original pushforward and proves closedImmersion_pushforward_isQuasicoherent_of_isQuasicoherent. Its immersionIdealSheaf_isQuasicoherent_of_isClosedImmersion then applies the checked native kernel construction. The existing original RestrictionPushforward and AffineBaseChange producers passed unchanged.

All three producer checks and the ordinary five-endpoint audit passed. The only axioms reported are propext, Classical.choice and Quot.sound. Detailed verification remains local.

This supplies the missing ideal-coherence input for the original arithmetic conormal frames. Those frame and adjunction attachments, unrelated-cover coherence, fixed-reference integral descent, global canonical Mumford section orders/base-unit normalization, and full DRR remain separate obligations.
