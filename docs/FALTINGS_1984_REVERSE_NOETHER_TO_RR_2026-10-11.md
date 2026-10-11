# Faltings 1984: bounded reverse sweep, Noether (§6) -> RR (§4)

**Branch:** `codex/faltings-branch`, keep this branch; no merge to main.
**Source:** Faltings, *Calculus on arithmetic surfaces* (1984), Theorem 6 p. 412 and Theorem 3 pp. 405–406.
**Acceptance status:** two new Lean sources are committed but **UNVERIFIED**: no compiler/kernel run, no new CI and no import into the umbrella root. The existing producer results mentioned below have separate older focused verification receipts. No new proof escapes or custom axiom declarations are intentionally introduced.

## Actual backwards dependency

```
§6 Noether Theorem 6:
  12 chi(omega) = <omega,omega> + delta_fin + delta_inf
   <= (A) genuine Mumford powered fractional-lattice comparison
   <= (B) its archimedean norm / Faltings delta calculation
   <= (C) global node-cotangent correction from semistable surface
   <= (D) identify determinant lambda and self-pairing kappa with original chi/omega^2

§5 Hodge Theorems 4–5:
   weighted vertical intersection negativity ALREADY has a model proof
   => still need a geometric fibre matrix, height/Jacobian comparison,
      global positivity and source's RR effectiveness corollary
   NOTE: these theorems depend on RR; they are NOT a logical route
   to prove RR from Noether. Track them on the backwards sweep
   as open obligations without fabricating a dependency.

§4 Faltings-Riemann-Roch Theorem 3:
  chi(L) = (L,L-omega)/2 + chi(O)
   <= (E) metric Serre identification chi(O)=chi(omega)
   <= (F) source-normalized arithmetic chi(H^0)-chi(H^1) using
         integral lattices, torsion and Haar volumes
   <= (G) source-exact change of chi under each of:
         i. horizontal section insertion (Theorem 1(iii) determinant isometry)
         ii. vertical fibre component (finite-field RR/adjunction)
         iii. infinite fibre/scaling
   <= (H) decomposition of each actual Arakelov divisor into signed
         versions of those generators
   <= (I) existence/independence of global Arakelov intersection §2.

These are *not* independent unconditional proofs in reverse order.
Theorem 6's original proof may use earlier geometric RR in families.
A conditional terminal theorem is acceptable only with that input
still explicit. Do not use Noether to prove its own prerequisites.

## Work now committed

1. `RequestProject/Faltings/Calculus/NoetherReverse.lean`

   `noether_node_family_of_powered_mumford` reuses EXACTLY
   `DRR.Noether.noether_degree_of_powered_integral_norm` and
   `DRR.Noether.boundaryCorrection_degree`. Given ONE nonzero
   powered scalar b whose lattice map is integral and with a calculated
   norm anomaly a(w), it derives

   ```
   12 deg(lambda)
     = deg(kappa)
       + sum_z e(z) [k(z):k(P_z)] log #k(P_z)
       + sum_{w|infinity} mult(w) a(w).
   ```

   Finite node exponents are **actual lengths** of the original
   `nodeCanonicalMap` cokernels, proved in
   `Mumford/SemistableBookkeeping`, not freely chosen coefficients.
   `noether_chiOmega_of_node_comparison` exposes *two more*
   independent identifications: chi(omega)=deg(lambda),
   (omega,omega)=deg(kappa), yielding the printed 1/12 equation.
   The b/norm hypotheses are NOT constructed for the original curve.
   Archimedean a must be IDENTIFIED with Faltings's invariant.

2. `RequestProject/Faltings/NoetherToRRReverse.lean`

   `rr_of_three_local_insertion_rules` uses existing checked
   `Faltings.rrQuadratic_vertical_step` to induct on a *finite
   list of actual eligible moves*. The local rules are supplied
   independently for horizontal, vertical, and infinite operations,
   **not** for all divisors. `rr_of_three_local_insertion_rules_global`
   uses a separate divisor decomposition. The final
   `rr_with_noether_constant_of_three_rules` substitutes the
   Noether constant only after an independently supplied
   metric Serre equivalence. In particular, equality of Picard
   classes `lambda(omega)=lambda(O)` does not assert equality of
   arithmetic Euler-characteristic norms.

## Precise reuse points (no duplicate code)

- Node correction producer: `RequestProject/DRR/Noether/Boundary.lean`;
  powered numerical comparison: `.../PoweredComparison.lean`.
- Picard-class geometric Serre is established by
  `RequestProject/DRR/HorizontalIteration/Serre.lean`;
  it does **not** produce the missing metric Serre identification.
- Original geometric integral insertion:
  `RequestProject/DRR/Divisor/CurveInsertionMaps.lean`,
  `arithmeticInsertion` (including H^1 and torsion).
- Global Mumford comparison model:
  `RequestProject/Mumford/GlobalMumford.lean` and
  `RequestProject/DRR/MumfordAbsoluteBridge.lean`;
  actual original-family dictionary, lattice comparison and
  metric normalization are not available.
- RR numerical step:
  `RequestProject/Faltings/RRVariation.lean`.
- Weighted fibre negativity:
  `RequestProject/Faltings/Calculus/WeightedFibreHodge.lean`.

## Minimal verification (one file per job, each <= 280 s)

```sh
timeout 280s lake env lean RequestProject/Faltings/Calculus/NoetherReverse.lean
timeout 280s lake env lean RequestProject/Faltings/NoetherToRRReverse.lean
```

After these complete, use a dedicated *small* audit file importing only
the two targets and printing the axioms of the five new named theorems.
Do **not** add these WIP imports to `RequestProject/Faltings.lean`
or trigger the repo-wide ~8k-job build without a completed geometric gate.
The working environment here has no `lake` or `lean`; GitHub Actions
minutes have been a constraint. Static source inspection is not a
substitute for kernel verification.

## Next non-duplicative geometric producer

The actual bottleneck for reaching original §4 is **(G.i)**: prove that
the existing original `arithmeticInsertion` carries Faltings's
point-Green determinant metric isometrically. Before attempting it,
construct the archimedean algebraic-to-analytic determinant comparison
on the same original H^0/H^1 sequence and the normalized point-fibre
residue metric. This is not achieved merely by checking a Green chart
cocycle. Use only source-linked determinant/metric constructions and
keep the GAGA/metric gap visible. In parallel, the §6 geometric
Mumford/nodal/global metric comparison is the independent hard gate for
an unconditional Theorem 6.

**Do not label Noether or RR formally proved until the powered comparison,
normalization, original chi and three local increments are instantiated and
the resulting Lean endpoints pass focused compilation and kernel audit.**
