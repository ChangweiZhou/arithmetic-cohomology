# Checked original tensor-frame generator normalization

The existing `ChartTensorGeneratorNormalization` source is now checked through a 15-project-source closure. Its four broad imports were narrowed to the accepted tensor-frame coordinate core. A single definitional normalization exposes `lineFrameIso.hom` as the actual `lineFrameMap`; statements and the constructed maps are unchanged.

- `framedTensorToLineIso_coordinate` computes the genuine three-frame tensor sheaf isomorphism on pure tensor sections over every subopen of an original frame chart. The resulting coordinate is exactly the product of the two original coordinates.
- `framedTensorToLineIso_generator` sends the tensor of the actual two frame generators to the actual target generator with coefficient one.
- The supplied frame cover and transition-product identity remain explicit. The later universal doubled-point specialization and global inclusion coherence are separate consumers.

The producer and ordinary three-declaration axiom audit passed on 2026-10-13 under the unchanged 180-second / 6500-MiB limits. All reports contain only `propext`, `Classical.choice`, and `Quot.sound`. No prerequisite rebuild was performed. The source's inherited candidate-status prose describes its earlier provenance; this note records the checked scope. Detailed source-bound receipts remain local.
