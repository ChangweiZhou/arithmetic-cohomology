# Parshin branch: loose ends closed (2026-10-10)

Module directory: `RequestProject/Parshin/LooseEnds/`. Everything builds against the
pinned Lean 4.28.0 / Mathlib, with no `sorry` or `axiom`. `Audit.lean` prints axioms;
each theorem depends only on `propext`, `Classical.choice`, `Quot.sound`.

## Formal debts discharged

| Previously conditional | Now proved | File |
|---|---|---|
| "Identification of `Ring.ord` with a DVR valuation is a separate statement" (`PicardCanonicalPetri.LocalCokernel`) | `ord_eq_addVal`: `Ring.ord R x = addVal R x` for `x ≠ 0` in a DVR; additivity; `ord(ϖⁿ) = n` | `RingOrdDVR.lean` |
| Picard / weighted Petri cokernel lengths stated as abstract `Ring.ord` | `petriLine_length_addVal` (= 2 v(s)), `weighted_petri_length_addVal` (= v(s)) | `PetriDVR.lean` |
| `IterationTwentyEight.petri_power_length` needed `[IsSimpleModule R (R⧸(s))]` | `weighted_petri_uniformizer_pow`: no hypothesis for a DVR uniformizer | `PetriDVR.lean` |
| `CorrelatedWedge.ordered_constant_of_mass_conversion` assumed the all-function/subset conversion | `sum_fun_minors` (all-function Cauchy–Binet, any comm. ring), `fullMinorMass_eq_factorial_mul_packetMass`, `fullPluckerNorm_eq_factorialNormalized`, unconditional `ordered_constant` (√5/5184) | `PluckerCounting.lean` |
| "Ind_v = 0 when the special-fibre Petri map is onto" (used informally) | `surjective_of_surjective_mod_maximal`, `cokernel_length_zero_of_surjective_mod_maximal` (Nakayama over a local ring) | `PetriNakayama.lean` |
| Ledger triangle asserted in prose | `M_of_N_DP`, `DP_of_N_M`, `N_of_DP_M`, and `arch_of_N_DP_M`. Any two of (N), (DP), (M) give the third **exactly when** the archimedean identity `S = 2c − 2A − 2δ` holds, and all three force it. | `LedgerRelations.lean` |
| Parshin thickness ⇔ index bound | `parshin_iff_index`: `W ≤ 3(D+δ)+C ⇔ Ind ≤ 2(D+δ) − A + c/4 + 3C/4` | `LedgerRelations.lean` |
| Direct-section accounting | `direct_section_defect`: finite part `4H + D₀ + 9D₁` gives defect `4/3 H − 8/3 D₀ − 3δ − log‖Ψ‖/3`. `direct_section_vs_index`: same H/D₀ coefficients as the reduced hyperelliptic ledger, so the two routes differ only archimedeanly. `direct_section_nonhyperelliptic`: for H = 0 the defect is ≤ −3δ − log‖Ψ‖/3. | `LedgerRelations.lean` |
| Genus-2 conditional | `genus_two_seven_fifths`: χ₁₀ ledger + Noether + a Bost-type δ formula + upper bounds `S₂ ≤ σ`, `log‖H‖ ≤ ℓ` give `W ≤ 7/5 (D+δ) + 6/5 σ + 48/5 ℓ + c − 12/5 c'` | `LedgerRelations.lean` |

What these do **not** do: no ledger is produced geometrically. The genuinely open
inputs are now each isolated as one named hypothesis:
- the archimedean identity (Arch);
- the contact/index comparison Ind = H + 2D₁ (Prop. 9.6, sketched in the source);
- the norm upper bounds in genus 2.

## Investigations

### Picard reduced-defect census, y³ = x⁴ + x + t, Δ = 256t³ − 27

Script: per prime with v_p(Δ) = k and g = gcd(6, k), net = [½(k − g) − 4c₂(1 − g/6)]·log p, with c₂ = 1.

The per-prime net is negative for k ≤ 7 and positive for k = 8, 9, 10 and k ≥ 12.

Census over all 0 < |t| ≤ 10⁵ (200 000 fibres):

- valuation histogram: k=1: 551 574, k=2: 10 885, k=3: 45 959, k=4: 22 495, k=5: 53, k=6: 10, k=7: 1, k=8: 1;
- **no fibre has positive net**; the maximum is −16.6, at t = 3;
- every k ≥ 6 is 5-adic, on t ≡ 7848 (mod 5⁶), i.e. the Hensel tower already in the repo.
  The single k = 8 case (t = −23402) is offset by a 10-digit prime cofactor.

Conclusion: within integral t, valuations high enough for a positive per-prime net are
only reachable p-adically. Their cofactor carries field-discriminant credit of order
log|t|, which dominates. This is consistent with the earlier tower computation; no
adverse example in this family.

### Genus-2 literature (standard web search, abstracts only)

- A Noether formula with Faltings δ and a Bost-type δ formula via ‖Δ₂‖ (χ₁₀) are standard:
  - de Jong, *Admissible constants for genus 2 curves*, arXiv:0905.1017;
  - the Szpiro discriminant paper arXiv:1310.7980, which also notes ω² ≥ 0 makes δ bounded below.
- I found no statement of a genus-2 Parshin-type `W ≤ κ(D+δ)+C` inequality with κ < 3 in these results.
- The 7/5 theorem above is therefore conditional, and its two norm bounds are the content.
- arXiv itself is blocked from this environment, so the full papers were not read.

### Local Petri dictionary (status)

| Local type | Index contribution | Status |
|---|---|---|
| Petri onto mod 𝔪 | 0 | Lean (Nakayama) |
| weighted node, coefficient s | v(s) | Lean (`weighted_petri_length_addVal`) |
| Picard line, coefficient u·s² | 2 v(s) | Lean (`petriLine_length_addVal`) |
| double conic, det = s | v(s) | Petri_branch determinant + `ord_eq_addVal` |
| hyperelliptic contact H | 4/3 coefficient | ledger only; the geometric comparison is open |

---

## Addendum (second pass, after Codex heads `df79226` and `3b78df3`)

Merged `codex/parshin-ramification@df79226`. The focused audits for
`PicardTheoremBFromStableModel`, `PicardNormalizationClosure`, `FixedSExcess`,
`PicardInvariantNormalization`, `StablePacketBridge` and `LooseEnds` all pass:
3437 jobs, standard axioms only.

### New Lean

- `PetriDVR.actual_petri_cokernel_addVal`: Theorem B's transported Petri
  cokernel (`PicardTheoremBFromStableModel.actual_petri_cokernel_length`) has
  length `2 · v_R(s)`. This is the "quotient length = normalized valuation" item on
  Codex's Theorem B remaining-obligations list.
- `ConductorComplement.lean` formalizes §§3–4 of
  `PARSHIN_VERSION_RAMIFICATION_COMPLEMENT_2026-10-09.md` as exact identities:
  - `complement`: `R_p + m·d_p = m·log p + m·S_wild`;
  - `complement_tame`, `wildExcess_nonneg`;
  - `reduced_eq_rad`: `R_red = log rad − d_bad + S_wild`;
  - `parshin_defect`: (4.1);
  - `parshin_defect_balanced`: (4.2);
  - `parshin_balanced_iff`: (4.3) as an equivalence with explicit constants;
  - `local_barrier`: `(3m − 3) log p` at `v_p(Δ) = 6m` with `e = 1`.

  The memo's arithmetic checks out. All geometric inputs remain hypotheses.

### Numerical test of (4.3) on y³ = x⁴ + x + t

(4.3) says `log Δ_t ≤ 6 log rad Δ_t + O(1)`, i.e. `log rad / log Δ ≥ 1/6`.

| sample | min `log rad Δ / log Δ` | max `½ log Δ − 3 log rad Δ` |
|---|---|---|
| all `1 ≤ t ≤ 10⁵`, `3 ∤ t` (66 667 fibres) | 0.661 (t = 70963, `83⁴ ∥ Δ`) | −13.6 |
| 5-adic Hensel tower, `v₅(Δ) = 6, 12, 20, 25, 30` | 0.67–0.78 | −65 → −241, linear decrease |

Mechanism: forcing `M | Δ_t` by congruences costs `t ≳ M^{1/3}`, so `Δ ≈ t³ ≳ M`.
Congruence constructions therefore leave a cofactor of size about `t²` and
keep the ratio near 2/3. A violation would need values `256t³ − 27` that are
almost entirely powerful. None occurs in range.

Status: true with a large numerical margin in range. Proving it for all `t`
means proving `rad(256t³ − 27) ≫ t^{1/2}`, a power-saving lower bound for the
radical of values of a fixed cubic. I know of no unconditional method giving
any power saving here; the available effective radical bounds are of
exponential/logarithmic type. P1 in the memo is the real frontier and is not a
formalization task.

Side remark (direct from (4.1)): taking `c₂ = c₁/4` cancels the bad-prime
discriminant for every `c₁`. Since `δ_F(C_t)` is bounded (compact smooth limit
`Y³ = X⁴ + 1`), the family statement is then equivalent to
`log rad Δ / log Δ ≥ 1/(2c₁) − o(1)`. The census supports any `c₁ ≥ 0.76`.
This is a statement about this one family only.
