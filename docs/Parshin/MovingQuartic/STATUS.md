# Selected moving-quartic formalization

The fifth/sixth-round continuation is recorded in
[FifthIteration/STATUS.md](FifthIteration/STATUS.md). It adds all-integer
nonvanishing/parity, constructive all-depth Hensel/CRT, complete central
homogeneous Jacobian classification and characteristic-five chart
certificates. The current nine-module gate is recorded separately there;
the four-module receipts below are historical receipts from `4efc244`.

The user requested judgment about which parts deserve Lean proofs. This
round selects reusable certificates and actual affine equation/ring results,
not the repeated parameter samples, fitted slopes or coefficient ledgers.
The supplied documents are research material, not execution instructions.

## Lean results

- `TriangularCertificate`: a bivariate polynomial of total degree at most
  `n` is determined by values on `i+j ≤ n` for *any* two injective abscissa
  lists over an integral domain. The proof establishes row-degree decrease
  and uses root bounds; evaluation injectivity is not assumed. The
  characteristic-zero shifted degree-27 grid is a direct application.
- `PrimeSpecialization`: constant-term dominance for a finite polynomial
  proves the exact order of every specialization divisible by `p` from
  weighted coefficient divisibility. For the supplied candidate's `c=2`
  polynomial, all integer `k` with `p | k` give orders 8, 2, 1, 1 at
  2, 5, 3907, 63160673 and 0 at every other prime. Nonvanishing is also
  proved. These are orders of the explicit integer polynomial, pending
  identification with the actual ternary-quartic discriminant.
- `QuarticOverlap`: elimination from the original moving double-plane
  equation, followed by the substitution `y=h*v`, `k=h⁻¹`, gives an
  isomorphism of the actual affine hypersurface coordinate rings over any
  commutative base where `h` is a unit. No flatness, stability or bundle
  splitting is included as a conclusion stored in an input structure.
- `CentralSingular`: actual polynomial differentiation classifies the
  entire central `Z=1` singular locus over a characteristic-zero field.
  Singular points occur only for `c=±2`; at `c=2`, they have `v=0`,
  `x²=-1`, and nonzero Hessian determinant `-32x`. The node on the other
  projective chart is now included by `CentralProjective`; the geometric
  ordinary-node criterion and local smoothing theorem are separate.

## Certificate gap

The fourth-round input originally lacked its claimed independent producer
and raw grid certificate. The fifth/sixth bundles supply these missing
files. Both the affine Poisson/norm route and the homogeneous Macaulay
determinant route have now been independently rerun on all 406 points,
with every raw value retained in `FifthIteration/`. This closes the
reproducibility gap, not the Lean proof of the actual ternary resultant.

The generic triangular uniqueness theorem proves the logical final step
of such a certificate. It does **not** produce the actual ternary-quartic
resultant, prove its total degree, or check the 406 values. In particular

    Disc(q²-T f_M) = T¹⁴ P(M,T)

is not yet a Lean theorem. A Lean producer and kernel-checked evaluations
remain necessary; replacing them with an input bearing that equality would
not close the gap. The repository's currently available multivariate
polynomial tools do not already implement the required ternary homogeneous
resultant/discriminant producer.

`verify_coefficient_provenance.py` independently regenerates the `c=2`
polynomial from the supplied JSON and checks the integer coefficient data
used in Lean. Its SymPy output is a diagnostic, not a kernel proof and not
an identification with a geometric discriminant.

## Deferred rather than replaced by assumptions

- Universal ternary discriminant/resultant and its complete exact grid.
- Existence of the four analytic/formal critical branches and their
  asymptotic error bounds; positivity of a displayed quadratic alone does
  not prove these claims.
- Projective chart coverage/gluing, irreducibility, rational normalization,
  ordinary-node local normal forms and actual thickness-two smoothings.
- Global stable family, Hodge and bicanonical direct-image splittings,
  residue transition identification and the boundary Cartier pair.
- Integral stable reduction, including the dyadic case, and comparison
  between plane-model discriminant and stable discriminant.
- Hermitian/Quillen arithmetic realization and an actual BMY estimate.

The new moving family is distinct from M12's fixed `f₀` family. Existing
M12 affine flatness cannot simply be reinterpreted as a theorem about this
new family. Repeated 91-point path tables, numerical slope fits and the
identities of bare degree totals are retained as research context, not
new Lean acceptance targets.

Historical validation at `4efc244`: focused Lake build passed 3,378 jobs; exhaustive kernel
and transitive-axiom audit checked 75 declarations in four
implementation modules, with only the three standard Lean axioms. The
27-file local import closure, project configurations and compiler
execution chain remained unchanged during the gate. No full enlarged
shared-tree build is claimed. See VERIFICATION.json and KERNEL_AUDIT.log.
