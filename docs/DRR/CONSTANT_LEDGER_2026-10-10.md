# Constant ledger: Wentworth / Addendum / Deligne constants

Sources (uploaded 2026-10-10):
- R. A. Wentworth, *Precise constants in bosonization formulas on Riemann surfaces I*, CMP 282 (2008).
  Theorem 1.3 (p. 340), Remark 1.5 (p. 340).
- R. A. Wentworth, *Addendum to "Gluing formulas…"*. Fay's constants (§1), Deligne's constant (§3),
  Definition 3.2, Proposition 3.3 (p. 4), equations (3), (5)–(10), (15).
- G. Faltings, *Calculus on arithmetic surfaces*, Ann. Math. 119 (1984): context for the Arakelov
  intersection and Noether's formula. Not needed for the identities below.

Lean: `RequestProject/Archimedean/ConstantLedger.lean`, audit in `ConstantLedgerAudit.lean`.
All theorems depend only on `propext`, `Classical.choice`, `Quot.sound`.

## What is checked

Notation: `L = log 2π`, `z = ζ'(−1)`, `c₁ = −8L`, `c₀ = −24z + 1 − 6L − 2 log 2`.

1. **Printed Proposition 3.3 is inconsistent** with Theorem 1.3 and Remark 1.5
   (`printed_prop33_inconsistent`). Proposition 3.3 is printed as
   `a(g) + c_g + 4π(g+1) log 2π = 0`. At `g = 1`, Remark 1.5 gives `a(1) = 0`, so
   `c₁ + 8π L = 0`, i.e. `c₁ = −8π L`. Theorem 1.3 gives `c₁ = −8L`. Since `L > 0`, these
   cannot both hold. The factor `π` looks like a typo. The coefficient is probably `4(g+1)`.

2. **With `4(g+1)` in place of `4π(g+1)`, the relation is consistent with `c₁ = −8L`**, and forces
   `a₀ = −c₀ − 4L` (`corrected_prop33_a0`). Substituting `c₀`:
   `a₀ = 24z − 1 + 2 log 2 + 2L` (`corrected_a0_value`). This is the value mirrored in
   `RequestProject/Archimedean/DeligneConstant_Lemma1.lean` as `wentworthDeligneA0`, so the
   repository's mirror agrees with the corrected relation.

3. **Remark 1.5 conflicts with the corrected relation.** Remark 1.5 gives
   `a₀ = c₀ − c₁ = −24z + 1 + 2L − 2 log 2`. Setting this equal to the value from (2) forces
   `z = (1 − 2 log 2)/24` (`remark15_forces_zeta_value`). That is about −0.0161. The true
   `ζ'(−1) = 1/12 − log A ≈ −0.16542`. So Remark 1.5's `a₀ = c₀ − c₁` cannot hold together with the
   corrected Proposition 3.3. One of the published statements is misquoted, or they use different
   conventions for `a(g)`. Jorgenson's sign convention (flagged in the Addendum as "a different sign
   convention") is a candidate. This needs checking against the published Addendum and Jorgenson [6].

4. **Equation (15) is algebraically consistent** with (10) (`delta_formula`):
   `δ_g = (2π)² e^{c_g/6} / ε_{g,2g−2} = (2π)^{g+1} e^{c_g/6}`, with `ε_{g,d} = (2π)^{g−1−d}`.

5. **Addendum (9) has the wrong sign on the λ exponent** (`printed9_forces_lambda_one`).
   Equations (6) `κ = 4π² c₀² λ` and (7) `κ = ε δ_g³` give `4π² c₀² λ = ε δ_g³`. The printed (9),
   `c₀ = (2π)⁻¹ (ε δ_g³)^{1/2} λ^{1/2}`, then forces `λ(M)² = 1`, so `λ(M) = 1` for every `M`. The
   relations (5) and (8) instead give `c₀ = δ_g e^{c_g/12} λ^{−1/2}`, i.e. `λ^{−1/2}`. The corrected
   form `c₀ = (2π)⁻¹ (ε δ_g³)^{1/2} λ^{−1/2}` is consistent with (6)–(7) (`corrected9_consistent`).
   The identity `ε_{g,2g−2} δ_g = (2π)² e^{c_g/6}` (from (10) and (15), `eps_mul_delta`) is what makes
   (5), (6), (7), (8) agree.

## Consequences for the repository

- `DeligneConstant_Lemma1.lean` (`wentworthDeligneA0`, `wentworthDeligneAg`, `jorgensonAg`) is
  consistent with the corrected Proposition 3.3 and with `a(g) = (1−g)a(0)` (checked in the
  definitions). It is *not* consistent with Remark 1.5's `a₀ = c₀ − c₁`.
- `jorgensonA0 = −24z + 1 − 2 log 2 − 2L` in the same file is neither `a₀` of Remark 1.5 nor
  `−wentworthDeligneA0` in general. The mirror claims `jorgenson_neg_deligne` as a proved identity;
  that identity is internally consistent, but the Jorgenson value is not checked here against the
  source.
- The Deligne-constant normalization used in the DRR gap analysis (`a(g) = (1−g)a(0)` with
  `a(0)` from the Addendum) is consistent with (2). Any statement that also uses Remark 1.5's
  `a₀ = c₀ − c₁` should be treated as inconsistent until the source is checked.

6. **Mumford constant for the tensor square is fixed by genus and `c₀`** (`kappa2_closed_form`).
   From (5), (6), (8), (15): `κ_{g,2} = (2π)^{2g+4} e^{c_g/2}`, which agrees with (7) at `n = 2`. With
   Theorem 1.3 (`c_g = (1−g)c₀ + g c₁`, `c₁ = −8 log 2π`): `κ_{g,2} = (2π)^{4−2g} e^{(1−g)c₀/2}`.
   The factor `(2π)^{−4g}` comes from `g·c₁/2`, the same kind of `log 2π`-shift as the `−4g log 2π`
   in the repository's Noether relation `(N)`. This is a consistency check, not a proof of `(N)`.

## Exponent ledger (Faltings p. 411)

`MumfordNoetherLedger.lean` records that Mumford (`13 λ₁ = λ₂ + Δ`) and Noether (`12 λ₁ = W + δ`) force
`λ₂ = λ₁ + W + δ − Δ` in any additive group of classes (`lambda2_from_mumford_noether`). It does not
assert either isomorphism. The DRR target `λπ(L)^{12} ≅ O(Δπ) ⊗ ⟨ω,ω⟩ ⊗ …` needs the Deligne
pairing relation for `L`, which this file does not cover.

## Repository claims that depend on the disputed constants

- `DeligneConstant_Lemma4.delta_P1` concludes `δ(P¹) = −4·log 2π`. Its hypothesis `h96` uses
  `wentworthJorgensonA0`, the constant in question. Remark 1.5 of the CMP paper states
  `δ(P¹) = 0` formally, which uses `a₀ = c₀ − c₁`. These two statements cannot both be taken from
  the repository's constants, so the `−4·log 2π` value should be re-derived from the source before
  it is relied on.
- `DeligneConstant.faltings_delta_identity` (`δ + 8 log 2π = −6c + a(g)`) is proved from the
  assumed `MetricRelations`. Its `a(g)` is the addendum's `wentworthDeligneAg`, which agrees with the
  corrected Proposition 3.3. Its consistency with Remark 1.5 has not been checked.

## What is not done

- No geometric input is supplied. The ledger only checks the published relations among constants.
- Equations (6), (7), (9), (11)–(14) of the Addendum are not encoded. Their derivation needs the Fay
  insertion formula and the Mumford isomorphism, which are not in this repository.
- `ζ'(−1)` is treated as a parameter. Mathlib does not evaluate it.
