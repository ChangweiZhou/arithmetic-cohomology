# Original supported H1 and native H0 row: checked 2026-10-14

The focused Lean 4.28.0 checks establish the following original-object results.

- Local rank-one frames on the actual affine support give quasicoherence, the existing affine localization criterion gives degree-one vanishing, and the original injective-presentation pushforward transports it to `restrictQuot` and the canonical insertion cokernel. The finite-support variant derives affineness from the actual finite morphism.
- For `C : ProjectiveFlatRelativeCurve K`, actual relative effective Cartier divisors `E F`, and `N` with `LocallyRankOne N`, both supported endpoint H1 groups and the original double-supported total H1 vanish. No ambient line-bundle H1 vanishing is assumed.
- `originalDoubleSupportedH0Row` is an exact row of the native integral `HR` modules over `O_K`. Its injection and projection are literally the cohomology maps of the original inner and outer sheaf maps, as proved by `_i` and `_q`.

The affine H1, affine QC-to-H1, section-module, supported H1, and supported H0-row audits produced respectively 3, 4, 4, 6, and 9 ordinary axiom reports, using only `propext`, `Classical.choice`, and `Quot.sound`. The unchanged affine-localization prefix was also revalidated. Exact source/config-bound capture SHA256 values are listed below.

- `verification/original-affine-h1-criterion0640/CAPTURE.json`: `01df767036e61a2f6d66b03d2e72c7ff2c80174baac60247145ce77cf8ef158b`
- `verification/original-affine-localization0648/CAPTURE.json`: `ca7964f45f5769cf6cc2242b43541c00836057a7fd4d674606687ed54250668b`
- `verification/original-affine-qc-h1-0657/CAPTURE.json`: `e1eeb5186017766ba5598ca025672d0085595e709ae2e63f9c4be0978f2015f6`
- `verification/original-section-module0705/CAPTURE.json`: `86b5b46531bc673498d35620b85209ec61545fc72353ac323e724e5af044604b`
- `verification/original-supported-h10727/CAPTURE.json`: `6199a6a8516d594851853170b0d579dccc705a5ba4a9c40fa930a98121086b37`
- `verification/original-supported-h0-row0733/CAPTURE.json`: `a6a827b0b4aff2b115a6d3e83bf9667e93ffbd0f3458aea7f6928d3abcd2ecff`

The publication includes the exact already-checked `LocalFrameQuasicoherent` donor used by this chain. Compatibility facades preserve all original public imports and unmoved declarations; they were not themselves compiled in these focused gates. This is not a full-branch build claim.

Remaining work includes actual supported H0 finite-projectivity, the corresponding integral determinant data, common-Cech/model normalization, and the compatible two-filtration/S6 comparison. No new result about those boundaries is claimed here. No stopped Mumford proof work was executed to prepare this publication.
