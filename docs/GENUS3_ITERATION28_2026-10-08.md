# Iteration XXVIII: the weighted Petri cokernel and the odd-prime branch test

## Selection

The supplied update is archived unchanged in `docs/Parshin/sources/iteration-twenty-eight/handoff.md`. Its genuinely new algebraic claim is stronger than the determinant calculation already in Iteration XXI: an actual cokernel equivalence, and hence an exact length statement. This checkpoint formalizes that claim for the existing presented weighted quadratic multiplication map, together with the special-fibre branch and chart tests. It does not repeat the coefficient identities or pretend that these tests constitute a stable curve construction.

## Producers

`PetriCokernel` uses the actual quotient by the relation `XZ-Y²=sW` and the existing `weightedPetri` map. The W-coordinate modulo `(s)` defines a linear map on this quotient. Its kernel is proved equal to the multiplication image, and it is proved surjective. The first isomorphism theorem produces

```
weightedDegreeTwo(s) / range(weightedPetri(s)) ≃ R / (s).
```

This works over every commutative ring, including nonfields. It is a module equivalence, not just a determinant equality. Exact quotient sequences from mathlib then prove additive length for powers of a non-zero-divisor. A regular parameter with simple residue module has quotient length N for its N-th power.

`PadicIndex` instantiates this result over the actual mathlib ring `ℤ_[p]` for every prime p. The residue module is proved simple from the known maximal ideal `(p)`, and p is a non-zero-divisor. Consequently the presented Petri cokernel at `s=p^N` has length exactly N. An explicit theorem proves these lengths unbounded over one fixed p-adic integer ring. No desired length equality is supplied as an input.

`SmoothOctic` proves `X^8+1` separable when 8 is nonzero in the field, and proves that the two partial derivatives of `w²-y⁸-1` cannot both vanish at a point on the chart when 2 and 8 are nonzero. It also proves the conic parameter substitution and elimination equation directly from the supplied relations.

`OddResidue` proves the nonvanishing needed for these tests in `ZMod p` for every odd prime, and instantiates separability and the Jacobian test there. The reciprocal branch chart has the same polynomial.

## What remains geometric

The degree-two module presentation has not been identified with the direct image of the relative dualizing square, nor the degree-one generators with its canonical sections. The weighted projective family, chart gluing, flatness, properness, relative smoothness and genus calculation are not constructed here. Thus this checkpoint does not claim a Lean theorem that an actual genus-three curve has good reduction while its geometric Petri index is N.

The local chart test and module producer are concrete parts of that proposed example. They do not by themselves prove `D_p=epsilon_p=0`, identify the plane discriminant with a geometric Cartier divisor, or identify the proposed `3N` lattice index. In particular `28N=9(3N)+N` is not formalized as geometric evidence: arithmetic on those numbers cannot construct the missing lattice comparison.

The graph-only stopping criterion remains contingent on realizing the same geometric family and its canonical lattices. It is not a global Parshin counterexample. The global chi18/Noether formulas and the project status recap were not duplicated as new proofs: their normalization and geometric producers remain the relevant obligations.

## Verification

Run `python3 scripts/check_genus3_iteration28.py` for the frozen-source focused gate. It scans the local import closure for forbidden proof shortcuts, builds an exhaustive public/private/generated declaration audit, and records source/compiler hashes. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The focused log and JSON receipt accompany this report. No full-repository build is claimed.

Final gate: **passed**, 3,182 focused Lake jobs; **27 declarations** across four producer modules (16 + 6 + 2 + 3), including generated/private declarations. Recursive audit found only `propext`, `Classical.choice`, `Quot.sound`. All ten local Lean files in the frozen import closure stayed unchanged; no forbidden source tokens were found.
