# Original horizontal/vertical finite contribution

The checked stalk, quotient, local-length, and residue-field chain now feeds the existing original finite contribution.

## Actual receiver

`RequestProject/Faltings/Calculus/OriginalHorizontalVerticalFiniteContribution.lean` preserves three complete original declarations: `originalHorizontalVerticalMeeting_finite`, `surfacePointResidueCard`, and `originalHorizontalVertical_finiteContribution`.

The new `originalHorizontalVertical_localQuotient_zeroDim_actual` derives zero-dimensionality through the checked literal surface-quotient/fibre-stalk equivalence and the actual fibre's Artinianity. `originalHorizontalVertical_finiteContribution_actual` then applies the existing finite-sum definition with that proof and the checked finite surface-residue theorem. Both geometric inputs are produced, with no extra premise.

The sum still uses the same actual finite meeting scheme, original surface point, original surface-stalk module length, and `log #kappa(x)`. The preceding [residue milestone](ORIGINAL_MEETING_RESIDUE_FIELDS_2026-10-14.md) preserves the true extension degree of the canonical `C.f` residue algebra. No degree-one replacement or alternative quotient has been used.

## Verification

Actual63277 completed2026-10-14 at05:48:37 UTC. Producer8.390s and ordinary audit3 10.631s passed on their first invocation, with only the standard axioms. The selected closure contains23 sources and21 retained predecessor families; no prerequisite build was appended.

Producer SHA256: `2134abfbcf11436db0e2bea5584671649c324192c0d772a752dba2975bcc63fc`.
Audit SHA256: `590716331306ad6570cacfc032692fbdf6265f05ecf045a8d82e520621864132`.
Capture receipt SHA256: `76859617851c54d4e2989ee7cb8311a73c1c7adee0af532a2f8aa75f2702f960`.

The three ordinary compatibility facades retain their original imports and every unmoved declaration. Their module imports are header-compatible; the broad facades were not compiled in this gate.

## Exact next boundary

This completes the bounded local contribution receiver. It does not identify that sum with the global arithmetic intersection pairing or prove the arithmetic Euler-characteristic increment for a vertical prime component.

The original RR target still needs the actual component sequence `0 → L → L(c) → i_*(L(c)|c) → 0`, its arithmetic chi comparison with both component H0 and H1, and finite-field curve RR/adjunction. Existing `SheafLambdaExact.sheafLambdaClass_exact` is the generic exactness donor; it is not itself that arithmetic-degree/metric comparison. A vertical component is not a finite-flat horizontal `RelEffCartierDivisor C.f`.

Further local variants are held. The next proof decision must address that original component input, or the separately recorded same-`arithmeticInsertion` Green norm comparison, rather than adding another numerical chi wrapper.
