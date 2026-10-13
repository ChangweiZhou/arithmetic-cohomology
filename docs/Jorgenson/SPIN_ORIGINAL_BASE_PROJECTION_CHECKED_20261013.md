# Original physical cover-to-base projection

The exact `ForwardSpinCoverPhysicalBaseProjection` source and ordinary audit passed two bounded checks on 2026-10-13, with four standard-only axiom reports. The historical candidate header is retained with the checked bytes; this note records the current verification scope.

The original geometric primitive-period maps are `(u,v) ↦ (2u,v)`, `(u,2v)` and `(2u+v,v)`. `originalCoverPhysicalBasePlane_factor` proves the actual complex-plane factorization, and `originalCoverToBaseTorusHom_deck_eq` proves deck invariance. The two `originalCoverPulledBack...Wave_eq_...CoverWave` theorems identify pointwise pullbacks of the original scalar and half-spin waves with the actual even/odd physical integer modes, including the diagonal shear.

Only proof access/normalization changed: the private half-circle helper is replaced by a coordinate of the already checked public deck-order-two theorem, and its `1/2` is normalized before simplification. Original definitions, statements and imports remain intact.

Deck invariance alone does not prove an exact two-sheet cover. The exact kernel, physical quotient fibre identification, associated spin-line and intrinsic form metric remain separate producers. Detailed verification records stay local; no full-branch build is claimed.
