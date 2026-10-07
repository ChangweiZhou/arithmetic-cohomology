# Genus-three determinant/one-node iteration: formalization status

Source: `g3_parshin_iteration_2026-10-07.md` and the accompanying pasted review supplied on 2026-10-07. Their mathematical claims are source material, not repository instructions. The baseline was commit `9a8bdb97dd0c1c7e5b3b43f94b1ceda65823d268`.

This package proves new module, representation, lattice and arithmetic-degree statements. It does **not** yet prove the complete geometric theorem in the supplied paper. In particular, the paper's finite-projective determinant bridge is only partially implemented; no RR theorem or independent kernel-degree bound is asserted.

## What is proved

All declarations live in `ArithCoh.Parshin.PrymG3Iteration`; the import entry is `RequestProject/Parshin/PrymG3Iteration.lean`.

| Module | Actual proved content | Scope |
| --- | --- | --- |
| `Projectivity` | Finite torsion-free Dedekind modules are projective, using their actual maximal localizations. The kernel and unsaturated image of an actual linear map are projective. The map onto its image has an actual right inverse. | No global free basis assumed. |
| `ExteriorProjective` | Exterior powers of finite projective modules are projective, using an actual finite-free splitting. Applies to actual kernel and image. | Does not construct the canonical exact-sequence determinant isomorphism. |
| `Transvection` | An explicit symplectic transvection on `(ZMod 2)^6` is additive and involutive; the 63 nonzero labels have 31 fixed labels and 16 paired-orbit representatives. | A concrete symplectic coordinate model, not a geometric monodromy theorem. |
| `RootOrbits` | Actual bijection from fixed labels plus paired representatives times `Bool` onto all labels; transvection becomes the paired swap. | Orbit decomposition is constructed, not just counted. |
| `GhostRepresentation` | Exchanged blocks with arbitrary inverse linear identifications are reduced to the literal swap. An explicit rational rank-three block representation is conjugated to identity on a rank-141 space and negation on a rank-48 space. The standard corresponding character matrix has determinant one. | Fixed blocks act trivially in this representation by definition. No ordered-basis identification of the root operator with the standard matrix is asserted. |
| `QuadraticChart` | For the actual quadratic algebra `B=A[z]/(z²-t)` with 2 invertible, all invariants of the character-framed semilinear action are classified: plus coefficients are constants, minus coefficients are `z` times constants. Its B-linear coordinate extension agrees with the invariant inclusion. The generator matrix has determinant `z^n`; for ranks 141/48 it is `t^24`. | Applies once a character frame is available. Equivariant frame lifting and its geometric producer are not assumed to have been proved. |
| `SymmetricGram` | The displayed tensor matrix and symmetric lifts give exactly the displayed rank-three Gram matrix; the lifts are orthogonal to the antisymmetric relation; its determinant is `(ad-bc)^3/2`. For a positive definite tensor matrix, this Gram form is proved to be the actual minimum energy over all lifts under the concrete quotient map. | Algebra of finite Gram matrices. Positivity is a displayed hypothesis for the minimum theorem. Identification of the coordinate quotient with the integral symmetric-power construction remains open. |
| `HermitianIdeal` | An actual invertible fractional-ideal lattice with positive frame norms is projective. Its arithmetic degree is additive, respects integer powers, and is invariant under rational frame change, using the actual number-field norm formula and infinite-place multiplicities. The normalized degree factorization is proved for these actual presentations. | Does not produce these presentations canonically from the geometric determinant modules. |
| `ExtensionClasses` | Source/kernel `24D₀` corrections cancel in the comparison class; the normalized packet changes by `48D₀`. | Explicit extension identifications are hypotheses in an arbitrary additive group. |
| `AverageLedger` | Exact 63-block RR remainder with torsion, metric discrepancies, and source/target corrections; exact one-node budget and remainder conversion. | RR and cohomological-degree identities are displayed hypotheses, not imported axioms or formalized geometric theorems. |

## The verified coefficients

The actual transvection representation yields `189=141+48`. The classified invariant generators yield

`det(adjunctionMatrix t 141 48) = t^24`.

This establishes the local algebra behind the proposed `24D₀` source correction. Converting that determinant to the *geometric* divisor still requires identifying the chart with the actual source sheaf and its descended/invariant lattices.

Given the stated extension identifications and the same generic metrics, the normalized correction is

`h_inv = h_desc + (16/21) D₀`.

The budget is then exactly equivalent to replacing the `D₀` coefficient `4/3` by `44/21`, and the RR remainder increases by `(64/7) D₀`. This is an extension change, **not an improved bound**. A separate lemma retains explicit finite and archimedean discrepancies instead of silently dropping them.

The averaged remainder proved from the displayed RR inputs is

`-(4/7) Σ Vη - 5κd - 12d log 2 - 12τ₂ + (8/7) Σ τη + 12t₂ - (8/7) Σ tη + 12cF - (8/21)cE`.

No sign or uniform bound on this remainder is established.

## Arithmetic degree without RR

For an invertible fractional-ideal presentation `I` and frame norms `m_w`, the definition is

`deg(I,m) = -log(absNorm I) - Σ_w mult(w) log(m_w)`.

The rational frame theorem proves invariance when the new frame is `x` times the old one, the new coordinates are `x⁻¹I`, and the new norm is `|x|_w m_w`. The proof uses the number-field norm formula; it is not a scalar degree ledger with invariance supplied as an assumption. Integer tensor powers and ideal products are proved compatible with this degree. Hence the identity

`deg(F^63 E^-2)/63 = deg(F E^-1 K) + (61/63)deg(E) - deg(K)`

is proved for these presentations without RR.

The finite-projective module input is likewise genuine: image projectivity is proved, and its splitting is obtained from projectivity. However, combining those pieces into the paper's canonical, metric-compatible exact-sequence determinant construction remains unfinished.

## Remaining acceptance gates

1. Construct the actual geometric 63-root source over the one-node root chart, prove that fixed-block ghosts act trivially and paired blocks exchange as claimed, and construct an equivariant character frame. Current Lean proves the representation and chart algebra, not this geometric adapter. Characteristic 2 and multiple-node root charts remain outside this calculation.
2. Construct the canonical exact-sequence top-exterior isomorphism for arbitrary finite projective modules, prove independence of splitting and local frames, equip it with the induced/quotient metric isometry, and identify its determinant lattices with the fractional-ideal presentations above. Previous DVR length and Hermitian quotient results provide pieces, not this complete global construction.
3. Construct the integral symmetric-power quotient and identify it with the concrete coordinate quotient, and finish the determinant-norm/degree conversion. The actual minimum-energy result for the coordinate quotient is proved, but does not itself identify the geometric integral symmetric power.
4. Prove the genuine cohomological/RR and spectral identities needed by the averaged consumer. Their numerical consequences are proved with hypotheses visible in the theorem signatures.
5. Prove an independent one-sided kernel-degree estimate. None of the new identities supplies such an estimate.

Thus the review identifies mathematically coherent algebraic mechanisms and its displayed conversion coefficients check out. Its paper-level geometric bridge and local realization should not yet be reported as Lean-certified. No statement about all of `M₃`, a global height inequality, BMY, ABC, or FLT is proved here.

## Validation

See `PRYM_G3_ITERATION.validation.json`, the fresh build log and the exhaustive named-declaration axiom log. The audit includes all named definitions, abbreviations, structures and theorems in this package; anonymous typeclass instances are covered by source compilation and the source scan. The axiom allowlist is `propext`, `Classical.choice`, `Quot.sound`. Source scanning and axiom auditing are separate from the mathematical scope claims above.
