# Independent regulator feedback: kernel-checked formalization

Status: **focused kernel verification passed**, following the human's explicit
request to resume verification on October 12, 2026. All seven mathematical
modules, their import entry point, and the audit compiled successfully with
Lean 4.28.0. The recursive audit covered **118 declarations**, with only
`propext`, `Quot.sound`, and `Classical.choice` in the recursive axiom set.
There are **44 named theorems**. The verified source set is published on
`codex/parshin-branch`; unrelated working-tree changes are excluded.

The source entry point is
`RequestProject/Parshin/IndependentRegulator.lean`. The attached feedback is
research material, not an instruction source. Existing unrelated working
tree changes are preserved.

## Relevant statements and their precise scope

1. `LocalLedger` calculates `21*(order/18-graphLambda)` for the three rows:
   `7*m/3`, `n`, and `n/12`. It sums weighted contributions and derives
   `H ≤ 3*(B+C)/7` from the explicit ledger
   `G=7*H/3+nodes+arch`, `nodes≥0`, `arch≥-C`, and an independent `G≤B`.
   Two explicit unbounded examples show that the ledger and a balanced
   product-formula account alone cannot bound contact.
2. `PicardCalibration` proves the actual auxiliary-point equation and rational
   parameter factorization. The quantitative height consequence is
   `|hNT-ht/3|≤Cpoly/6+Cell`, conditional on the three separately stated height
   input estimates. A cycle correspondence coefficient is retained as an
   explicit hypothesis; it is not assumed to identify Ceresa and Gross–Schoen
   height conventions automatically.
3. `PicardSupport` uses integer Bézout identities to separate the numerator
   factors from the denominator, show their common divisors divide 2, and
   show the squared fraction remains reduced.
4. `PicardHeightNorm` proves actual homogeneous norm bounds
   `M/2≤P≤M`, where `M=max(m²,n²)` and `P=max(|m²-n²|,n²)`, and the logarithmic
   estimate `|log(P)-log(M)|≤log(2)` when `M>0`. This supplies elementary
   height-norm arithmetic instead of assuming its conclusion. The formal
   identification with an absolute Weil height remains separate.
5. `CianiCharacters` uses the actual Mathlib module `⋀[ℚ]^3 (Fin 6 → ℚ)`.
   It constructs the exterior basis, proves the functorial action is diagonal
   with the specified characters, characterizes its fixed submodule by
   coordinate support, and obtains dimension 8.
   `TensorProjection` supplies the Klein-four action laws and an explicit
   coordinate equivalence to `((ℚ²⊗ℚ²)⊗ℚ²)`. It also excludes fixed vectors
   in the original six-dimensional representation.
6. `QuarticCalibration` proves the classical I/J invariant formulas, the
   discriminant in the stated invariant normalization, the auxiliary curve
   equations and the j-expression away from `c²=432`. It does not prove an
   identification of this invariant discriminant with Mathlib's polynomial
   resultant, or construct the actual elliptic group law or a Ceresa height.

## Literature check and geometric boundaries

The Gross–Schoen formula applies here to a smooth **nonhyperelliptic generic
curve**. The smooth hyperelliptic row means a special fibre with finite contact
order, not a generically hyperelliptic curve on which χ18 vanishes identically.
The integral divisor identity and graph coefficients are supported by
[de Jong, *On the height of Gross–Schoen cycles in genus three*, Sections 5,
8–9](https://arxiv.org/html/1711.02990). These geometric and analytic results
are not formalized from first principles by this new module: their numerical
consequences have explicit inputs.

The special Picard correspondence is an independent arithmetic comparison:
[Laga–Shnidman, *Ceresa cycles of bielliptic Picard curves*, Theorem 5.19](https://math.huji.ac.il/~shnidman/CeresaBPC.pdf).
It does not supply a corresponding theorem for the Ciani family.

The rational representation calculation does not construct Ciani H¹,
an equivariant Lefschetz injection, its primitive quotient, a projected Ceresa
cycle, or an L-function identity. In particular the primitive-quotient claim
still needs that geometric identification and the invariant/quotient comparison.
No new regulator bound, arbitrary-graph sign theorem, or global BMY inequality
is claimed. The isogeny norm/parity warning already has a formal counterpart
in `PolarizationSwitch/Review.lean`; duplicating it adds no new mechanism.

## Verification handoff

Verified: seven mathematical modules, an import entry point, and a recursive
namespace axiom audit rejecting every axiom except `propext`, `Quot.sound` and
`Classical.choice`. The source scan contains no proof escapes. The source
hashes and compiled artifact hashes are recorded in the verification receipt.

`python3 scripts/check_independent_regulator.py` uses the shared one-slot
launcher and isolated temporary oleans, without launching another full Lake
build. Its optional `--reuse-receipt` argument reuses only a successful prefix
whose source, artifact, direct-import and configuration fingerprints still match;
after the first mismatch the
remaining sequence is recompiled. The final receipt records `PASSED`.

The repairs did not weaken any mathematical assumptions. They addressed a
reserved identifier, reducibility in finite rational-character certificates,
explicit finite enumerations, coordinate-map inference and explicit typing of
the tensor-to-wedge index map. The coordinate identity is now proved by equality
of linear maps on the exterior basis, avoiding an expensive sum expansion.

The earlier pause receipt is historical: its queued run stopped before any
module passed. The explicit resume authorized only these focused checks. The
full repository build was not resumed. This is verification of the stated
local algebra, linear representation and conditional height deductions; it
does not remove the geometric boundaries listed above.
