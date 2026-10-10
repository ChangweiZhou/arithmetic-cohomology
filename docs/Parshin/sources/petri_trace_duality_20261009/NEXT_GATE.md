# Next gate: trace-dual Petri evaluation on one finite cover

**Baseline:** `ChangweiZhou/arithmetic-cohomology`, `codex/parshin-ramification`, `d7e53249a116a92884b2ebb5c21c9f293e3eb265` (checked October 9, 2026). **No push or Lean check was performed in this independent iteration.**

## Do not add more evaluation points

For `a=5^(2m)`, take the single projection `pi=[Y:Z]` of

`C_a: (a+1)(XZ-Y^2)^2+a(X^4+Y^4+Z^4)=0`.

Over `R=Z[1/10]`, `a` is a unit, the centre `[1:0:0]` is disjoint from `C_a`, and the pullbacks of the three disjoint base sections `Y/Z=0,1,2` give a finite flat Cartier divisor `D` of rank 12. The fibre algebra at value b is

`A_b = R[X]/(X^4 + (1+a^{-1})(X-b^2)^2 + b^4+1)`.

The actual coefficient-evaluation matrices on `H^0(C,omega)=R^3` and `H^0(C,omega^2)=R^6` have globally selected maximal minors `1` and `2`. Thus the Plucker content ideals are the unit ideal at every q>=7, regardless of fibre branching and nodal thickness. No 60-point or locally selected fibre packet is needed for *finite algebraic primitivity*.

## Formalize three concrete producers

1. **Swapped finite projection + Cartier evaluation:** adapt `RequestProject/Parshin/Petri_branch_2/FibreAlgebras.lean`, `Evaluation.lean` and `PluckerPacket.lean` with the *unit a* rather than unit `2a+1`. Construct the degree-12 inverse-image Cartier divisor on the actual plane scheme, the associated `omega` and `omega^2` evaluation maps, and selected minors `1`, `2` as maps from the actual direct-image cohomology modules. The known `AdjoinRoot.powerBasis'` construction is reusable.
2. **Universal quartic residue duality:** for arbitrary monic `f∈R[T]` degree 4, `tau(g)=coeff_T^3(g mod f)`. Prove `A ->+ Hom_R(A,R)`, `u |-> (v |-> tau(uv))`, is a linear equivalence whose Gram determinant is `1` in the power basis, *even for non-étale fibres*. Establish `Tr(g)=tau(f'(T)g)` and `det(m_{f'})=disc(f)`. Reuse the S6 determinant/Serre duality and existing monic algebra tools; do not invent `tau` by assuming its desired nondegeneracy.
3. **Geometric and metric transport:** derive the relative finite-flat dualizing map and placewise integral metric comparison. At the complex place use the normalized pencil `G+(1+1/a)Q^2` and retain the **arithmetic frame factor `a`** at 5. Supply an actual positive Hermitian quotient norm for the single global Plucker section. A perfect algebraic pairing alone does not provide it.

## Nonnegotiable regression cases

- **Parasitic prime:** `a=25`, old `[X:Z]`, base x=2, q=23; the fibre polynomial is `51Y^4-104Y^2+529`, its discriminant valuation is 2, but the whole curve is geometrically smooth mod 23. The residue pairing determinant stays 1 while the ordinary trace determinant has valuation 2.
- **True thick nodes:** q>=7 dividing `3a+1` with k=vq(3a+1). The new `[Y:Z]` packet has both unit maximal-minor contents, regardless of k; the stable boundary should still be six nodes of thickness k. Do not infer the stable model from the packet matrices.
- **Other nodal factors:** q>=7 dividing `a-1`, `2a+1` or `5a+3`. The projection `[Y:Z]` remains finite because q does not divide a. Verify the plane/stable lattice comparison rather than changing the projection.
- **Distinguished 5-adic place:** the nonreduced plane double conic must be replaced by a stable hyperelliptic model. The plane-model Petri matrix is a unit, whereas its *stable* Petri index is expected to be m. Construct this change of lattice explicitly, not as a supplied number.

## Exact stop condition

After the above geometric realization, prove one signed, globally legal arithmetic estimate for the actual determinant section. This must account for finite index, archimedean norm, normalization scalars, stable Hodge correction and base-field terms in *one expression*. Determine whether subtracting thickness-weighted boundary costs gives a bound in the **reduced** node count. If the remaining estimate requires simply assuming `sum rad ≥ c log a`, report it as the missing theorem; do not relabel the determinant identity a conductor estimate.

**Do not count additional minors, add another family, or run more polynomial sweeps until this metric/arithmetical gate is addressed.**
