# Actual two-term trace and arithmetic torsion tests

The two-column trace comparison is now constructed for every actual morphism
`f : O(a) ⟶ O(b)` on projective space over a commutative ring, with `0 < N`.
The source term lies in horizontal degree -1 and the target term in degree 0.

`twistHomTwoTermData_actual_map` identifies the polynomial horizontal matrix with
the genuine sheaf map on all Čech cochains. `twistLaurentCechIso` reconstructs
actual sections in every integer degree, and `twistLaurentToCech_naturality`
proves the literal cochain-map square. `twistHomTwoTermActualCechIso` identifies
the polynomial total with the mapping cone of that actual sheaf-induced Čech
map. Its differential retains the negative source Čech differential and positive
horizontal map.

The endpoint `twistHomActualConeTraceMap_quasiIso` proves that the existing
residue trace maps the transposed Laurent total quasi-isomorphically to the
full N-shifted module dual of this literal Čech cone. Its specialization
`p1X0ActualConeTraceMap_quasiIso` uses the actual multiplication morphism
`X0 : O(-3) ⟶ O(-2)`. No K-projectivity assumption on a resolved sheaf's Čech
complex is introduced.

For the actual morphism `2 : O ⟶ O` over `P1_Z`, the constructed cokernel sheaf
`p1TwoCokernel` is finitely presented. Its actual sheaf cohomology satisfies
`H0(F) ≃ ZMod 2`; a nonzero two-torsion section survives on an actual affine
chart, whose section module is proved nonflat over Z. The literal same cone
has both the augmentation quasi-isomorphism to the Čech complex of F and the
trace quasi-isomorphism. `p1TwoTwistMap_sigma` verifies that the genuine map's
Laurent matrix is exactly the constant 2.

The focused `TwoTermActualTraceAudit.lean` check passed. All eighteen full
interfaces were printed and every named axiom closure uses only `propext`,
`Classical.choice`, and `Quot.sound`. Exact source, recursive-input and artifact
hashes are recorded by the focused receipts. No full project build or CI result
is asserted.

The explicit shifted-dual degree-two homology calculation `H2 = ZMod 2` has
passed its focused check and named audit: the residue quotient of the actual dual Laurent total
is transported through the actual trace map to the full `dualCx` of the same
Čech cone. This retains nonzero two-torsion. The fixed-degree ordinary-dual `H1 = ZMod 2` comparison is also checked on
that same actual cone. `TorsionDerivedAudit.lean` prints the eight exact
differential/residue/dual-degree interfaces; every closure uses only `propext`,
`Classical.choice`, and `Quot.sound`. The complete regression round therefore
has twenty-six named standard-only closures.
The finite projective model's comparison over one common actual Čech realization,
geometric Ext gluing, chosen-embedding Serre assembly, and canonical integral
SERRE-lambda remain open. S6 is not complete.
