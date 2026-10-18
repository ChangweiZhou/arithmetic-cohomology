# Checked frame-to-fixed-ideal component maps

Two producers and their ordinary four-endpoint audit passed local Lean checks on 2026-10-13. The audit uses only `propext`, `Classical.choice`, and `Quot.sound`.

`FrameToFixedIdeal` constructs the literal linear equivalence from a genuine rank-one frame, through the native principal-span equivalence, into a fixed submodule. Its underlying value is exactly the frame coordinate acting on the reference generator. The full component map commutes with a given coefficient equivalence whenever the actual reference generators obey that frame transition.

`ExteriorFrameToFixedIdeal` specializes this to the native top-exterior map of an actual coefficient-module equivalence. The scalar is the determinant in the supplied actual bases. No equality of transport maps is an input.

The generic component assumes genuine frames, nonzero reference generators, their exact fixed-submodule span identities, and the corresponding generator transition. Original curve-specific producers of those inputs still require verification. The two original H4 tensor/inverse-dual squares, global integral norm descent and canonical Mumford isomorphism remain open. Detailed build metadata remains local.
