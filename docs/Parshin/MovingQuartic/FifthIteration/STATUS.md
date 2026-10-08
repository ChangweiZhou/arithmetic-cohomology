# Fifth-round proofs and sixth-round certificate follow-up

The selected results replace finite sample tables by uniform constructions
and check actual chart equations. Source documents remain research input,
not instructions. No new input structure stores any desired geometric
conclusion. The shared DRR work has been left to the other chat.

## Kernel-proved results

- `PrimitiveBoundary`: the explicit polynomial satisfies `G(k)=100 Q(k)`.
  Every integer value of Q is nonzero, by exhaustive residue exclusion
  modulo 11 and polynomial congruence. For every odd integer k, G is nonzero
  and `v₂(G(k))=2`; the prior even-parameter theorem gives order 8.
  These are candidate-polynomial statements until discriminant recognition.
- `SimpleRootLift`: for any integer polynomial and modulus, a root and a
  derivative inverse modulo that modulus construct roots at every positive
  power. The proof derives quadratic Taylor divisibility from actual
  polynomial coefficients and explicitly constructs each successive lift.
- `FivePrimeCRT`: kernel checks supply the simple roots and inverse data at
  `(p,k₀)=(3,1),(5,2),(7,2),(17,1),(31,3)`. For every n≥1 the proven Hensel
  construction and CRT produce a positive odd natural k with
  `k < 2·55335ⁿ`, preserving each original residue class and with `pⁿ | Q(k)`
  at every selected prime. Its valuation-output theorem proves `v₂(G)=2`,
  `v₅(G)≥n+2`, and the other four selected orders at least n. No roots at
  higher depth, valuations, or CRT height bounds are supplied as assumptions.
- `CentralProjective`: the actual central c=2 homogeneous equation is
  `(X²+Z²)²+2XZY²=0`. Its complete nonzero homogeneous Jacobian locus, over
  any characteristic-zero field, is `[0:1:0]` together with the finite
  locus `Y=0, X²=-Z², Z≠0`. The finite central-chart identity is proved
  against the previously constructed moving equation. The missing point
  has actual chart Hessian determinant -4; the earlier finite Hessians
  remain nonzero. This is a Jacobian/Hessian result, not a constructed
  projective scheme or a proof of three thickness-two smoothings.
- `FiveNodeChart`: actual X=1 slice polynomials and their derivatives are
  used. Two integer polynomial identities imply `Y-Z-2=0, Z²+2Z=0` at every
  Jacobian zero in characteristic five. They are checked by `ring` in Lean;
  the external Groebner computation is not a proof input. Consequently the
  entire chart singular locus over every characteristic-five field consists
  of `(Y,Z)=(2,0),(0,-2)`, with nonzero actual Hessians 1 and 2 in this chart.
  The actual homogeneous equation and its X derivative exclude all further
  singularities on X=0, for every parameter satisfying k²=4. The actual
  parameter derivative is a unit at the infinity point and zero at the
  finite point. The finite point corresponds to `[2:0:1]` in the Z chart;
  the second is the previously missed `[1:2:0]`.

All concrete root/modular checks are supporting certificates for uniform
theorems. The numerical CRT sequences, percentage tables, and bare slope
arithmetic were not made into new Lean modules.

## What the sixth bundle adds

It provides a homogeneous Macaulay producer independent of the affine
Groebner/Poisson route. Both routes were rerun from the actual gradients on
the full 406-point triangular grid. The supplied coefficients agree with
the previously published coefficient JSON. This makes the missing
computational evidence reproducible and supports the candidate formula.

`verify_resultant_grid.py` retains the affine norm, infinity resultant,
actual result and expected value for every point in `RESULTANT_GRID.json`.
`verify_macaulay_grid.py` constructs the universal degree-seven Macaulay
matrix from all three genuine gradients, checks its affine parameter
dependence, and retains the full 36×36 determinant and 9×9 auxiliary minor
for each point in `MACAULAY_GRID.json`. The two results have opposite signs
because the affine route uses the opposite quartic. All 406 comparisons
agree after that sign is applied.

These are exact SymPy diagnostics, **not kernel proofs** of the 406 values.
The universal ternary resultant/Macaulay theorem, its degree-27 bound and
the certified determinant evaluations remain unimplemented in Lean.
The generic triangular uniqueness theorem cannot yet be applied to an
actual Lean discriminant producer. No claimed discriminant equality is
inserted as an assumption to conceal this gap.

The sixth round's complete C₃ calculation is useful as a future integration
target: it narrows the required finite places to a specified list, including
two nodes at prime 5. Its exact all-prime stable mass is not yet a Lean
result. The budget percentages and conditional W/D predictions are research
diagnostics, and do not close the arithmetic comparison.

## Remaining bridges

1. Actual universal ternary discriminant producer, degree bound, and
   kernel-certified grid evaluations.
2. Projective scheme realization and the ordinary-node/local Morse
   criterion applied to these actual charts, including characteristic two.
3. Actual Hensel critical-point trajectories and completed local smoothing
   rings. The prime-five unit response alone does not prove thickness.
4. Identification of G with the stable discriminant, with irreducibility,
   proper/flat/stable integral models and local comparison at every place.
5. Hodge/Quillen/arithmetic Noether comparison for the same family, and a
   global arithmetic estimate. Neither an all-parameter D formula nor BMY
   has been proved here.

## Verification

The final focused package build and exhaustive kernel/axiom audit are
recorded in `VERIFICATION.json` and `KERNEL_AUDIT.log`. Source/configuration/
compiler hashes cover the frozen local import closure. This is a focused
gate, not a fresh full build of the concurrently changing repository.

The gate passed **3,384 Lake jobs**, checking all **193 declarations in
nine implementation modules**. Only `propext`, `Quot.sound` and
`Classical.choice` were found. All **32 local proof sources**, project
configuration files and compiler-chain hashes matched after the gate.
The other chat published its disjoint DRR work during this gate; that
changed Git HEAD without changing any frozen proof dependency.

Reproduce the computational diagnostics with Python and SymPy 1.14.0:

```sh
python verify_resultant_grid.py
python verify_macaulay_grid.py
```

Archive/input/output provenance is retained in `INPUTS.json`.
