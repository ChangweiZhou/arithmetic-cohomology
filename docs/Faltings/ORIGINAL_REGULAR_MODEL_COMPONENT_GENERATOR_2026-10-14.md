# Checked original regular integral model component generators

Focused producer and ordinary audit2 passed on 2026-10-14 under unchanged Lean 4.28 / Mathlib.

`originalProjectiveCurve_isLocallyNoetherian` derives local Noetherianity of the actual projective-flat curve surface from its proved proper morphism, hence local finite type over the Noetherian integer base. No extra Noetherianity assumption is imposed.

`originalRegularModel_componentStalk_regularGenerator` assumes the original surface is integral, every original local ring satisfies the defining regularity equality (maximal-ideal spanFinrank equals Krull dimension), and every such local dimension is at most two. For each point of the SAME actual vertical component it produces an actual t generating the literal native immersion stalkMap kernel, with t nonzero and multiplication by t injective. Its prime/height-one property is supplied by the previously checked actual component-stalk theorem, and its generator by the checked regular-local algebra chain.

The explicit integrality, regularity and dimension bounds are genuine original surface hypotheses. They are not inferred from the weaker ProjectiveFlatRelativeCurve record, and no arbitrary Cartier frame or principal-ideal input replaces them.

Producer SHA256 d7fe6594df55bd3bb9b58e9ad7590dee9ee617797af2d9b594dd31a02bc5a3e7; audit SHA256 e48bfef7e385fecd0388f1bea99fb136afeb5b970ab8e94e310b5efc318387c5. Producer exit 0 (6.77s), audit exit 0 (7.36s), two reports using only propext, Classical.choice and Quot.sound. Exact own-header import artifacts and retained accepted predecessors were hash-qualified. No whole-branch or CI claim.

This closes the explicit original-regular-model-to-actual-stalk-generator adapter. Spreading these generators to actual ideal-sheaf rank-one frames on the whole surface, including the complement's unit ideal, remains open. The next bridge preserves the original kernel inclusion through actual affine modules, finite presentation, principal-neighborhood basis and sheaf restriction isomorphisms, reusing accepted kernel quasicoherence and PositiveTwist donors. Canonical O(D+C) inclusion, component finite-field cohomology/RR, volume-exact arithmetic chi and adjunction/global pairing remain open.
