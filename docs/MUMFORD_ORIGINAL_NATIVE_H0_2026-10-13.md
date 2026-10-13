# Original native H0 transport, 2026-10-13

The original scheme base-ring action, its derived cohomology carrier, and the cohomology map induced by a literal module-sheaf isomorphism now have checked narrow cores. The original H0-to-sections equivalence is also checked with its scalar action.

The two native comparison theorems prove that PNCoh.HR_linearEquiv_of_iso sends H0 exactly as the same sheaf isomorphism sends global sections, including the original R-linear RestrictScalars wrappers. The inputs are an actual scheme, its base ring map, a module-sheaf isomorphism, and compatibility of the chosen algebra structure with that base map. The commuting square is proved.

Four producers and two ordinary axiom audits passed local Lean 4.28 checks. All eight reports contain only propext, Classical.choice and Quot.sound. The incoming native source needed its base-ring universe matched to the original Scheme.{0} interface, an explicit Abelian namespace and local scalar-wrapper instance, and unambiguous restriction-of-scalars parentheses. Detailed verification records remain local.

Five compatibility facades retain their old imports and remaining declarations while re-exporting the moved interfaces. Those broad facades were not compiled.

The next attachment is the original finite-flat Cartier divisor's H0-to-chart map and its actual intrinsic section map. The original curve H4 reference comparison, global Mumford descent and end-to-end DRR remain open.
