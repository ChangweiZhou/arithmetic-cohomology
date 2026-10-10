# Constant ledger: conditional Wentworth / Addendum / Deligne relations

This note accompanies `ConstantLedger.lean` and `MumfordNoetherLedger.lean` from
`claude/drr-gap-attack-20261010`, pinned at
`928461a64ef83401502da5fa34a213dbdefc7641`. The repository comparison below uses
main `e19c784f6d8d44cf4e29803ad35551f0227fe2b1`.

The Lean statements are conditional algebra: they derive consequences from the
relations explicitly supplied as hypotheses. They do not prove the cited analytic
identities, identify geometric normalization conventions, or evaluate ζ′(−1).
The integration checks passed for all three included proof modules and both ledger
axiom reports. The two ledger reports contain only standard axioms. The optional
wiring axiom report is omitted after its resource-bounded dependency traversal
aborted; the wiring proof module itself passed, but no completed wiring axiom
report is claimed.

## Source attributions to reconcile

The branch attributes its input relations to R. A. Wentworth, *Precise constants in
bosonization formulas on Riemann surfaces I*, CMP 282 (2008), Theorem 1.3 and
Remark 1.5; the Addendum to *Gluing formulas…*, equations (3), (5)–(10), (15),
Definition 3.2 and Proposition 3.3; and G. Faltings, *Calculus on arithmetic
surfaces*, Ann. Math. 119 (1984), §6, p. 411.

The calculations below test those transcribed relations. A contradiction between
transcriptions does not by itself locate a typo in a paper or resolve a difference
of normalization. The original equations and conventions must be checked before
using these relations as analytic or geometric inputs.

## Conditional algebra proved by the ledger

Write L = log(2π), z for an arbitrary real parameter, c₁ = −8L, and
c₀ = −24z + 1 − 6L − 2 log 2.

1. `printed_prop33_inconsistent` derives a contradiction from the encoded
   relation a(g) + c_g + 4π(g+1)L = 0 together with a(g) = (1−g)a₀ and the
   encoded c₁ value. At g = 1 the first two relations would force c₁ = −8πL.
2. Replacing the coefficient by 4(g+1), `corrected_prop33_a0` and
   `corrected_a0_value` derive a₀ = −c₀−4L = 24z−1+2 log 2+2L.
   Adding the separate hypothesis a₀ = c₀−c₁ forces
   z = (1−2 log 2)/24 (`remark15_forces_zeta_value`). The theorem does not
   identify this parameter with the actual Riemann zeta derivative or prove an
   inequality for that derivative.
3. `delta_formula` and `eps_mul_delta` derive the stated δ_g and ε_{g,d}
   power identities from their definitions.
4. `printed9_forces_lambda_one` shows that the encoded positive λ^{1/2}
   expression, combined with 4π²c₀²λ = εδ³ and the positivity hypotheses,
   forces λ = 1. `corrected9_consistent` verifies the alternative λ^{-1/2}
   expression algebraically. The source attribution and geometric convention
   remain separate checks.
5. `kappa2_from_relations` and `kappa2_closed_form` derive
   κ_{g,2} = (2π)^{2g+4} exp(c_g/2) = (2π)^{4−2g} exp((1−g)c₀/2)
   from the supplied relations. They do not construct a Mumford isomorphism.

## Exact comparison with the repository constants

On pinned main, `DeligneConstant_Lemma1.lean` defines

- `wentworthDeligneA0 z = 24z−1+2 log 2+2 log(2π)`;
- `wentworthJorgensonA0 z = −24z+1−2 log 2−2 log(2π)`.

These are exact negatives. The file proves
`wentworthJorgensonNegDeligne`; the earlier version of this note incorrectly
said that the second formula was not the negative of the first. The definitions
agree algebraically with the ledger's alternative 4(g+1) normalization, but that
agreement does not authenticate an external quotation or identify an actual metric.

The encoded additional relation a₀ = c₀−c₁ remains a distinct conditional
hypothesis. In particular, claims about δ(P¹) or a Faltings delta normalization
must retain their stated metric/constant hypotheses until the source conventions
and geometric identifications have been established.

## Mumford / Noether exponent ledger

In any additive commutative group, the assumed relations 13λ₁ = λ₂+Δ and
12λ₁ = W+δ imply λ₂ = λ₁+W+δ−Δ. The second lemma rewrites the assumed Noether
relation as W = 12λ₁−δ. These are valid bookkeeping consequences, not constructions
of line bundles, discriminant sections, integral lattices, or comparison isomorphisms.

## Fit with the constructed heat zeta

Pinned main already contains the actual two-term positive-power heat expansion
and the constructed positive-spectrum zeta continuation. The accepted analytic
integration also derives the finite-part derivative and spectral determinant,
cutoff and expansion independence, and the spectral log-norm correction.
`ZetaLogNormWiring` preserves two convenient names for existing consequences;
it contributes no new heat, Mellin, determinant, or anomaly argument.

The remaining substantive attachments include the actual Quillen/Bott–Chern
metric comparison, GAGA and the integral determinant lattice, and the global
Mumford/Deligne isomorphism with its normalized metric. Neither ledger supplies
these inputs or completes arithmetic DRR.
