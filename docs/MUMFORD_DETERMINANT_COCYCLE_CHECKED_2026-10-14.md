# Actual determinant and inverse-determinant transitions: checked

Focused checks finished 2026-10-14 at 20:34:57 UTC on `codex/mumford-branch`.

The unchanged original `RankFrameTransitionsCore.lean` (SHA256 `6e14466aa3689f29a90cd490214c16cce45738be481f7a03060c170877536621`) and `DeterminantCocycleCore.lean` (SHA256 `578fa3af0a2a7ed61165751cf98a2692a522dd83e867a8b434af1ff62c89a57b`) are freshly accepted.

The actual frame-change matrices obey composition and restriction; their determinants form the actual determinant cocycle. Reversing the frame change gives the normal/inverse-determinant cocycle. `determinant_normal_transition` proves that the two transition functions are mutual inverses. The inverse-dual convention is preserved, and no cocycle identity is assumed.

The [ordinary audit](../Verification/MumfordOriginalDeterminantCocycleAudit.lean) passed with five reports containing only `propext`, `Classical.choice`, and `Quot.sound`. The three-call receipt SHA256 is `2b5987985a9add9c146c2dffabfd34ebf9ae361a831e6d3385b1e9ace0a12206`; the 11-source closure reused eight accepted families with own-header/source/artifact qualification.

This closes the determinant-transition prerequisite in gap 1. Original arithmetic determinant/normal-determinant receiving specialization, ambient projective canonical and sheaf tensor attachment, actual `omegaAdj`, and omega/omega-square native H0 P/T remain open. A subsequent sheaf-tensor attempt stopped at missing official import metadata before any compiler call; it is not included as checked work here. No whole-branch or final Mumford claim is made.
