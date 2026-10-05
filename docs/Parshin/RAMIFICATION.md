# Frey ramification iteration

Source: `sources/frey_ramification_test.tex`, copied verbatim from the user's
Downloads folder. Its executable instructions and companion computations are
source material, not instructions to the agent. This iteration is on `codex/parshin-ramification`;
the paused universal-evaluation attempt has not been pushed.

The scope follows the user's revised strategy: prove deductions using explicit
standard inputs, while postponing construction of the complete arithmetic
geometry. This is a proof iteration, not a claim that every statement of the
manuscript has been formalized.

## Checked components

| Module | Formalized content |
| --- | --- |
| `Ramification/Invariants.lean` | Weighted I/J syzygy and Jacobian; both partial derivatives; centered cubic; normalized invariants and coarse j identities/derivative; collision lattice bridge; cyclic discriminant constant conditional on the raw resultant formula. |
| `Ramification/Tensor.lean` | Enumeration and signs of S3; the actual declared symmetric tensor contraction over Q; restriction equals I. The finite expansion is proved by ordinary Lean tactics. |
| `Ramification/Gram.lean` | Four-sheet holomorphic disk mass with open-disk exhaustion; annular integral; cubic majorant; root normalization; two-row complex Gram determinant comparison from a positive semidefinite remainder; scalar disk/annulus comparison; full block determinant and its logarithm. |
| `Ramification/Height.lean` | Cost derivative, positivity and maximum; improved height and Noether deductions; exact constants; annular and ideal savings retained. |
| `Ramification/Transition.lean` | Ciani product specialization, t^28 factor, elimination, residue factor, determinant t^3, units mod 13, gradient transversality over characteristic zero/13 extension fields, and valuation/frame accounting. |
| `Ramification/K4.lean` | Actual cycle matrix and residue frame; conservation; all ordered distinct three-row minors; 16-term anisotropic Gram determinant; equal-width coefficient 16; actual change-of-frame determinant factor; six perturbation values. |
| `Ramification/Results.lean` | Exact finite degree retaining the residual ideal; average over embeddings; height and coefficient-two BMY conclusions composed from local restriction data and the earlier skeletal theorem; absolute-delta relaxation. |

The main composed theorem is
`ArithCoh.Parshin.Ramification.frey_from_restrictions_and_skeleta`.
It proves

```
h <= (1/2) log c + C_H - (1/2) log Lambda(k) - J
e + Delta + delta <= 6 log c + K_S - 6 log Lambda(k) - 12 J
e <= 2 Delta - delta + K_B - 6 log Lambda(k) - 12 J
```

with the source's exact constants, not rounded decimal replacements.
The leading coefficient remains 2. Neither an abc bound nor a global
subcritical coefficient is asserted.

## Input boundaries

`FreyRestrictionData` contains the degree and norm identities for the actual
arithmetic determinant section, positive root norms, the orthogonal Hodge
block identity, positive semidefinite restriction remainder, holomorphic
four-sheet open-disk restrictions and their values, scalar domain restriction
on every pair of strictly smaller disks,
and the arithmetic height formula. It contains **no final height or BMY
inequality and no final numerical minus-block determinant estimate**.
The scalar restriction includes the integral of the pointwise annulus
majorant; its construction from the global curve is still an interface.
The concrete radial integral, open-disk exhaustion, scalar prefactor and
determinant comparison are proved separately.

The boundary correction removes the original `DiffContOnCl` requirement on
the full disks: their boundaries touch branch points, where the coefficient
functions blow up. The interface now requires only `DifferentiableOn` on
the open disks. `holomorphic_smaller_disk` proves the closed-disk hypothesis
for each strict subdisk, and `four_sheet_disk_mass_open` proves the endpoint
bound from subdisk mass domination. The scalar proof exhausts both disks
simultaneously with radii `t*k` and `t`, for `0<t<1`, and applies continuity
only to its explicit quadratic lower bound. It assumes no boundary
continuity or full-radius radial integrability of the coefficient functions.

The discriminant interface reuses the previously proved circle/bridge-flow
argument. Compatible harmonic skeleta, Tate j valuation, prime factorization,
and domination by the full stable node length remain explicit geometric
inputs. Numerical arithmetic Noether remains a standard input.

`cyclic_discriminant` is a conditional calculation from the raw resultant
identity and normalization. That raw resultant identity has not yet been
constructed inside Lean. The conditional nature is part of its signature.

## Remaining manuscript-specific work

- Identify `cianiProduct` with the normalized ternary resultant discriminant.
  `transition_discriminant_polynomial` proves the displayed product's
  specialization, **not** that missing identification.
- Construct the weighted complete-intersection smooth/flat model, adjunction
  and the intrinsic residue frame from algebraic geometry. The algebraic
  elimination and transversality obstructions are proved; the model is not.
- Prove full SL3 invariance of the tensor contraction and the reflection
  quotient/degree statements. The restriction computation and rational
  coarse-j derivative are proved, but the numerical ramification count does
  not by itself prove the ramification indices.
- Construct the actual Frey restriction data (sheet parametrizations,
  disjoint-domain measure identification, automorphism characters and
  positive remainders) from the curve.
- Construct general mixed disk/annulus determinant bounds, Laurent-residue
  orthogonality, nodal asymptotics and the smoothing's period frame A(t).
  The K4 polynomial and its exact frame factor alone do not prove those
  analytic statements.
- Establish the local valuation orders intrinsically. Current transition
  order lemmas compose explicitly stated valuation product/unit rules.

None of these missing bridges is silently inserted as a new global axiom.
Conditional lemmas are not reported as proofs of the underlying geometry.

## Paused attempt

The earlier universal-evaluation files are preserved outside the Lake source
glob at
`/Users/pencilbard/Documents/arithmetic-cohomology-universal-paused-20261005/`.
They remain uncommitted and unpushed. The previous committed Parshin modules
remain intact; their provenance and validation records are retained.
