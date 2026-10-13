# Original point ideal comparison preserves insertion

The existing incoming `originalClosedImmersion_idealModulesIso_ambient` is now checked with its exact proof body in a narrow core. It proves that the canonical closed-image ideal comparison commutes with the literal ideal inclusion into the original structure sheaf.

`complexFibreOriginalPointUnitKernelIdealIso_inclusion` specializes this to the already checked original point unit-kernel equivalence. Its composite with the actual ideal-data inclusion equals the original insertion-sequence map. No scalar-rescaling equality, new smoothness premise or replacement map is assumed.

Both producers and the ordinary recursive two-report audit passed. Only propext, Classical.choice and Quot.sound occur. The broad NestedAmbientNormalization facade is updated atomically to re-export the exact moved declaration while preserving its old imports and remaining body; that facade was not compiled. The separate incoming universal product-ideal/inclusion and finite-flat rank-two chains still require their own narrow validation.
