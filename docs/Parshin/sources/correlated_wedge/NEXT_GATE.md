# Next single gate: metrized correlated determinant

**Pin:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification@a009fce554a839` (2026-10-09). This is a research handoff, not an assertion of an implemented Lean theorem.

**Completed independent theorem:** In the Picard complex degeneration `y^3=x^4+x+t`, the 12-point `y=0,1,rho` evaluation packet satisfies, in standard increasing-index Fubini--Study / Euclidean frames,

- `Pl(E_omega) = 6 sqrt(2) t^(-1/3)(1+o(1))`;
- `Pl(E_omega2) = 3 t^(-4/3)(1+o(1))`;
- `Pl(E_omega2)/Pl(E_omega)^4 -> 1/1728`;
- in `Petri_branch.Plucker`'s **ordered row selection** convention the limit is `sqrt(5)/5184`.

All exact leading constants are checked in `verify_correlated_wedge.py`.

**Implementation / theorem acceptance criteria:**

1. **Geometric evaluation:** Instantiate the actual finite flat degree-12 divisor on the Picard family and its `omega`, `omega^2` evaluation maps. The monic quotient algebra and coordinate evaluation matrices exist in related repository modules. No abstract map may be postulated to have the target wedge norm.
2. **Determinant metric:** Identify the coordinate Euclidean full minors with the exterior-power of the genuine Hermitian evaluation maps. Include the explicit `sqrt(r!)` conversion for ordered row minors and the symmetric-tensor normalization.
3. **Analytic limit:** Prove the smooth normalized family and convergence of roots and source Hodge/bicanonical Gram metrics, giving an *intrinsic* nonzero correlated limit (coordinate value not necessarily `1/1728`).
4. **Finite/archimedean coupling:** Use one rational section of the same determinant line; include different/codifferent, stable Hodge-lattice changes, and the full archimedean norm. At the 5-adic double-conic family, recover `v_5(det Petri)=m` from the geometric stable Petri map, not a coordinate matrix with arbitrary parameter.
5. **Original target:** Only after (4), seek an upper bound with the reduced boundary `R`, including `3(D_thick-R)` and normalized field discriminant. The Picard tight-boundary cancellation alone is not a conductor theorem.

**Stop condition:** An uncancelled `c log t` in the *genuine* correlated norm must be reported. One-sided estimates on the two Plucker factors separately do not certify their quotient.
