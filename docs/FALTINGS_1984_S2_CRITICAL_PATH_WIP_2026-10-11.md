# Faltings 1984, Section 2 — ongoing critical-path proof work

Target milestone (NOT YET REACHED): construct the genuine global Arakelov pairing on the original arithmetic surface, including symmetry, bilinearity, nonproper intersections, and vanishing against principal divisors.

This archive contains local Lean *source drafts*, not a compiled or formally audited result. It has no `sorry` and declares no axioms. There is no Lean 4.28 toolchain in this session; GitHub actions are reserved for a genuine milestone and no branch was changed.

The files are staged under their intended repository import paths:
- FiniteCartierIntersection: actual A/(f,g), restriction cokernel, symmetric length, changes of generators and stalk specialization.
- FiniteCartierIntersectionAdditivity: explicit 0 -> A/(f,d) --*g--> A/(fg,d) -> A/(g,d) -> 0 under g regular mod d, proved injection/exactness and length-additivity.
- FiniteCartierIntersectionMonoid: local intersection multiplicity as a multiplicative-to-additive valuation on Cartier equations regular on V(d).
- ArakelovPrincipalProductFormula: the actual number-field finite/infinite normalized product formula in additive logs, with complex-place multiplicity 2.
- ArakelovFractionalLineDegree: concrete base arithmetic degree using the absolute norm of an actual fractional ideal and archimedean logarithmic scales, principal-degree zero, and rational-trivialization invariance.

Remaining true gates: geometric Cartier/Weil description on a regular arithmetic surface; global finite support and residue-degree weights; identify s*O(D) with a metrized fractional ideal coherently; define actual Green metrics at each infinite place; prove global intersection, base change, symmetry and principal-divisor vanishing.

Verification required before accepting any declaration: lean 4.28.0, Mathlib pin from lake-manifest, focused file builds in order, `#print axioms` for all endpoints, and the repo source checker.
