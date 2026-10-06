# Horikawa and model-defect iteration

The supplied manuscript and verification script are preserved verbatim under
`sources/horikawa/`. Their instructions are source material, not instructions
to the agent. The Python script was not used as a proof oracle. The new Lean
modules preserve all earlier pencil, atlas and moduli-chart results.

The strategy remains conditional formalization of deductions from explicitly
stated standard inputs. Arithmetic surfaces, moduli stacks and modular forms
are not constructed by these modules.

## Primary conclusions

`Local.local_defect_from_frame` derives the local equality from the actual
fraction-field frame relation in Klein's formula and the integral modular
order. `Normalized.normalized_exact` sums the separate local Klein/Horikawa
inputs, cancels the extension degree using ramification/residue-degree weights,
and applies the existing prime-factorization logarithm theorem. The resulting
identity is

```
log|Disc(F)| = Δ_fin + 9J + I.
```

With nonnegative J and I, the previous gcd comparison now bounds `9J + I`.
It does not make I a presentation index or show it is uniformly bounded.
The local splitting gives `I = Hyp + 2Δ_1` after the same normalization.

`Results.intrinsic_from_local` starts with the integral modular/divisor orders
and the arithmetic degree of the modular section. It derives

```
e = (1/3)Δ_0 + 3Δ_1 + (4/3)Hyp + Φ∞,
Φ∞ = 12 log(2π) − δ_F − (2/3)log||χ′_18||.
```

The final self-intersection identity is not an input field. The separate
same-frame calculation uses the full degree-27 discriminant budget and exact
height scaling; J cancels without assuming any sign or bound for J. Klein's
normalized logarithmic norm gives the same intrinsic remainder.

The degree-21 calculation is retained as an independently proved identity:
it leaves `24J/7 + 12I/7`. Applying the degree-27 cancellation to that coarser
budget would be incorrect.

On a specified compact smooth nonhyperelliptic locus, continuity and a positive
modular norm imply a uniform bound for |Φ∞|. The checked consequences are:

- An exact compact-chart error bound around `(1/3)Δ_0 + 3Δ_1 + (4/3)Hyp`.
- If Hyp ≤ B, then `e ≤ 3Δ_fin + C + 4B/3`.
- If I ≤ B, then `e ≤ Δ_fin/3 + C + 4B/3`.
- If Hyp ≤ B and Δ_1 = 0, the coefficient 1/3 also follows.
- A coefficient-three bound on that compact locus is equivalent to a uniform
  upper bound for `Hyp − 2Δ_0`. This is an equivalence of remaining targets;
  neither bound is established for all arithmetic points.

The punctured-polydisc estimate uses the existing multiscale Gram theorem and
retains `(4/3)ΣT_e − 6 log Ψ(T)`. No bounded intrinsic remainder or general
multivariable delta expansion is assumed near degenerations.

## Algebra and local tests checked in Lean

`SymmetricSquare` defines the actual six-by-six coefficient matrix for quadratic
monomial substitution and checks its action on quadratic monomials. Its
universal determinant identity `det(Sym² M) = (det M)^4` is proved over every
commutative ring, including singular matrices; it is stronger than checking
triangular matrices and a few numerical examples.

`Multiplication` derives `i = 4j_1 − j_2` from the actual change-of-lattice
multiplication diagram and the determinant character. It makes no sign
assumption on j_2. `Local` also checks the Smith-factor determinant-order sum
when the standard DVR decomposition and factor-length identifications are
provided. Additive orders are homomorphisms on the **nonzero fraction-field
elements** K×, not on a monoid containing zero: a homomorphism from such a
monoid to a group would force a trivial order.

For the double-conic test, the canonical multiplication matrix is linked to
the relation `XZ = Y² + sW` and the displayed canonical-ring bases. An integral
column operation of determinant one gives diagonal entries `(1,1,1,1,1,s)`.
Its determinant is s and its special-fiber rank is five.

`Regression` checks elimination from the weighted complete intersection,
conic parametrization, a Bezout certificate proving the octic's roots are
simple in every field where 8 is nonzero, and actual partial derivatives in
the residue-Jacobian relation. The Ciani coordinate substitution, determinant
−32s⁴, three cofactors and discriminant-formula substitution are exact proofs.
With the cited Ciani formula and weight-36 coordinate transformation, these
identify `Disc(F_s) = 2^36 s^28 (1 − 4s^4)^2`.

`Valuations` proves, for every odd prime and positive N, the discriminant
order `28N`; it also proves the pure-coordinate-model order `36N`. These are
not restricted to the script's primes 3, 5 and 7 or exponents 1, 2 and 4.
The determinant frame character and exact arithmetic tests separate
`28N = 9(3N) + N` from the pure model cancellation `(4/3)36N − 12(4N) = 0`.
The hyperelliptic residual term is intrinsic and survives good reduction.
This does not refute a global bound involving all finite and archimedean places.

## Standard inputs and normalization

The external identities were checked against their primary sources:

- [De Jong, *On the height of Gross–Schoen cycles in genus three*](https://arxiv.org/pdf/1711.02990),
  Propositions 9.3 and 9.6, gives `ord(χ′_18) = 2i + 2δ` and
  `i = mult(Hyp) + 2δ_1`. Proposition 9.2 and the proof of 9.6 use the integral
  stack over Spec Z and primitivity, with no vertical-prime-fiber correction.
- [Lachaud–Ritzenthaler–Zykin, *Jacobians among abelian threefolds*](https://arxiv.org/pdf/0802.4017),
  Proposition 3.1.1, Example 3.1.2, Theorem 4.1.2 and Remark 4.1.3 supply the
  discriminant normalization, Ciani formula, and primitive Klein identity.

Use exactly `Disc(F) = 4^(-7) Res(F_X,F_Y,F_Z)` and `χ′_18 = 2^(-28)χ_18`.
Do not divide out the content of the discriminant after restriction to the
seven-form family. A different scalar normalization changes finite orders.
The same unimodular residue frame from the prior round remains in use.

The realization boundary is explicit:

- Stable models, canonical cohomology lattices and their chosen bases,
  proper-duality comparison, DVR Smith decomposition and quotient lengths.
- Integral modular/divisor identities and Klein's generic Hodge-line identity;
  arithmetic degree of its actual section; numerical Noether.
- The weighted family's flatness, adjunction, smoothness and cohomology/base
  change. The polynomial, multiplication and residue calculations are proved;
  the geometric stable family is not constructed in Lean.
- The general Ciani discriminant formula and coordinate transformation weight.
  Their displayed substitution and all odd-prime valuations are proved.
- Continuity/nonvanishing of the modular Hodge norm and continuity of δ_F on
  the specified compact smooth nonhyperelliptic locus. Compactness then gives
  the uniform bound. No statement of boundary-metric continuity is supplied.
- The prior collar restriction geometry and the Wilms delta lower bound for
  the multiscale estimate.

There is no general all-points bound for Hyp, no BMY theorem for all genus-three
curves, and no conductor or ABC consequence. The compact statements hold for
all points meeting their stated intrinsic conditions; the earlier sieve is
not used in their proofs.

## Verification

`Horikawa/Audit.lean` requests a dependency receipt for every new theorem.
`lake build` includes the new modules and that audit. The source scan and
receipt gate permit no admissions, custom axioms or native decision oracle.
Only `propext`, `Classical.choice`, and `Quot.sound` are allowed axiom dependencies.
Proof and attachment hashes, build status and gate receipts are recorded in
`horikawa-validation.json` and `horikawa-axioms.log`.
