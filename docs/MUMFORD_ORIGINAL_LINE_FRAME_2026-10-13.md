# Original line-frame representation: checked milestone

The original `lineFrameIso` constructs the actual line sheaf from its own sectionwise local frames and covering family. The transition cocycle is derived from those coordinates, and the actual glued map is proved invertible using the original local-isomorphism criterion. Its coordinate equation is checked; no chart-comparison isomorphism is assumed.

Three narrow producer files and the ordinary audit passed local Lean 4.28 checks. Five reports use only `propext`, `Classical.choice` and `Quot.sound`. The checked modules are `ModuleLineCoordinatesCore`, `LocalIsomorphismCore`, `LineRepresentationCore` and `OriginalLineRepresentationCoreAudit`. The original local criterion required only deletion of two definitional site-membership rewrites.

Five import-preserving compatibility facades are included atomically and remain uncompiled. Their remaining declarations are preserved. Detailed verification records remain local.

Next: derive these sectionwise frames and finite affine common frames from the original locally-rank-one hypothesis, then attach the actual dualizing-line and squared-line chart maps. Original reference coordinates, H4 fixed-ideal transport, global descent, canonical Mumford section/orders and full DRR remain open.
