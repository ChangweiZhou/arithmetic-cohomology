# Original whole-sheaf frame gauge

The original compatible-section gauge now defines a module-sheaf morphism on every open. Its action on each actual chart frame has exactly the forced original coefficient. For two frame presentations of the same sheaf, the resulting morphism equals the intrinsic map through that original sheaf.

The two narrow producers passed local Lean checks. The ordinary four-endpoint audit reports only propext, Classical.choice and Quot.sound. The proof repair uses the already checked actual chart-frame extensionality and section-coordinate equality; the statements and geometric inputs are unchanged.

OriginalOmegaDivisorChartMultiplicationSquare and OriginalS6MiddleGaugeSheafMap retain their previous imports and re-export the moved declarations. These two compatibility facades were not compiled. Historical source-only comments in the incoming code describe its earlier state; the narrow checked scope is the three new core/audit files in this commit.

Next: actual native pullback-chart naturality and the squared sheaf comparison. The original arithmetic omega frame construction, unrelated-cover coherence, fixed-reference integral norm descent, and full canonical Mumford/DRR theorem remain open. Detailed verification records stay local.
