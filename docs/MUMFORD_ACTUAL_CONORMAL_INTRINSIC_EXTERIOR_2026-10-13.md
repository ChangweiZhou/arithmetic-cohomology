# Actual arithmetic conormal intrinsic exterior comparison checked

OriginalConormalIntrinsicExterior constructs an isomorphism from the genuine sheafified top exterior power of the original arithmetic embedding's conormal sheaf to its actual globally assembled determinant line. It uses the same original free-frame coordinates, proves their restriction and determinant-cocycle compatibility, and applies the genuine sheafification comparison. No target isomorphism or comparison equation is supplied as a premise.

The original TopExteriorBasisNaturality, PresheafChartLocalBijection, ChartCoordinateComparison and ChartCoordinateSheafification producers passed with unchanged mathematical bodies. The incoming intrinsic-exterior proof was adapted to the checked original conormal assembly with narrow imports; its only local proof repairs remove a redundant terminal tactic and explicitly expose the official Basis.ofEquivFun coordinate theorem before the existing restriction proof.

The two ordinary audits contain fifteen reports, all using only propext, Classical.choice and Quot.sound. The original unchanged prerequisite producers are already present in this branch; this commit adds their foundation audit and the actual intrinsic-exterior source/audit. The source's historical candidate-status paragraph records its pre-check origin; this note records the now-checked exact revision. Detailed verification records remain local.

Next are the explicit sheafification-unit coordinate equation, its coefficient-one arithmetic generator specialization, and identity/composition laws for changes of frames of the same sheaf. Identification with the intrinsic relative dualizing sheaf, comparison of different projective embeddings, and the canonical Mumford section/orders/descent remain open.
