# Scan summary, 2026-10-10 (second pass)

> **Target correction (see `DISCUSSION_RECORD_2026-10-10_FOURTH_SCAN.md`, §2.1).** Where this file says "BMY(3)", it means target (B): W ≤ 3Δ + C, equivalently H ≤ 2Δ₀ + log‖j_ν‖ − ¼δ_F + C. The repo's Picard theorem, `PicardGeneralMechanism.signed_defect` and `DoubleConicCompensation.target_iff` use target (T): W ≤ 3(Δ + δ_F) + C, equivalently H ≤ 2Δ₀ + 2δ_F + log‖j_ν‖ + C. (B) implies (T) when δ_F is bounded below.

This is the short summary of `DISCUSSION_RECORD_2026-10-10_NEW_COMMITS.md` (commit `bbc2402`). That record has the full tables, derivations and status tags. Section 5 below lists what changed on this branch after `bbc2402`.

**Status tags:**

- **[repo]** cites a module with a focused-check log.
- **[note]** is a paper-level note on a side branch.
- **[derived]** was derived in the record and is not machine-checked.

---

## 1. What was new at the scan points

- **`codex/parshin-ramification`, 9 commits [repo].**
  - Seven build the completed Picard node:
    - base map `z ↦ U³`, `q ↦ V³` injective over any commutative ring;
    - the ℤ/3 grading;
    - cover injection;
    - conductor `s⁴`;
    - coordinates `T = U + V`.
  - One proves the general Petri class identity `9λ = I + D`.
  - One proves the Petri–Wronskian packet determinant `s²·det(O)·a₀²·Wr`.
  - The commits come with 6 focused-check logs. All show build OK, kernel pass, and only the axioms `propext`, `Classical.choice`, `Quot.sound`.
- **Four note branches [note]**, markdown only. Three are archived on the trunk. `codex/petri-contact-normal-form-20261010` (`4ed1cf1`) is not.
- **`main` (`0c7c783`).** Universal Weierstrass cubic: graded ring, monic flat charts, and `StableFamily` conditional on H1–H6. There is no check receipt in the repo.
- **`muse-branch` (`67391bd`).** Scalar Laplacian spectral resolution, conditional on `ScalarGreenOperatorCore`. There is no check receipt in the repo.
- **`claude/dazzling-hypatia-rr4nof` (`e10c10b`).**
  - It adds `LooseEnds/*` and `CONDITIONAL_INVENTORY_2026-10-10.md`, with no check logs.
  - `LooseEnds.CompletedInjectivity.completedBaseMap_injective` proves the same statement as `PicardInvariantNormalization2.completedBaseMap_injective`, which is on the trunk (`954997e`).

---

## 2. Step 1: mechanisms

| Label | Content | Status |
|---|---|---|
| N1 | Completed Picard node. Proved with no domain or normality hypothesis: base injection, cover injection, ℤ/3 grading, conductor `s⁴`. Open at scan time: `SeriesNode(πⁿ)` a domain and integrally closed; the global atlas. | [repo] |
| N2 | Petri excess. Class identity `9λ = I + D`. Signed defect `W − 3(D+δ) = (4/3)(I − 2D) − log Ψ/3 − 3δ + c/3`. | [repo] |
| N3 | Separating node. `det ν = s²·h`, with `h ≡ unit·Wr_M(P) mod π`, where `Wr_M(P)` is the genus-2 Wronskian at the attachment point. | [repo] |
| N4 | Contact normal form. `det ν = u·s²·τ` on the versal base. Test arcs give `I − 2D_sep = m` for every `m`, so there is no local bound at Weierstrass attachments. | [note] |

---

## 3. Step 2: Deligne-pairing forms

### 3.1 Petri line and W

- **Setup.**
  - The Petri material is the Petri line `P = λ₂ ⊗ λ⁻⁴ = K ⊗ λ⁻³`, with `K = ⟨ω,ω⟩ ≅ λ₂ ⊗ λ⁻¹`.
  - Its degree is `deg P̄ = W − 3h = ¾W − ¼(Δ+δ) + const`.
  - The Petri residual is `H_Petri = I − 2D₁`, with class `9λ − δ₀ − 3δ₁`.
- **Formula for W [derived].** Comparing the two degree formulas for `P̄` gives

  `W = (4/3)H_Petri + (1/3)Δ₀ + 3Δ₁ + (1/3)δ − (4/3)log‖j_ν‖ + const`.

  These are the coefficients of the χ₁₈ identity `e = Δ₀/3 + 3Δ₁ + (4/3)Hyp + Φ∞`, obtained here without de Jong's theorem.
- **Archimedean prediction [derived].** Matching the archimedean terms predicts

  `log‖j_ν‖ = ½·log‖χ′₁₈‖ + δ_F + const`.

  This is not checked.

### 3.2 Restriction to Δ₁ [derived]

- **Elliptic side:** `9λ_E − δ₀^E + 3ψ_Q = 0`.
- **Genus-2 side:** `−λ_M + 3ψ_P − δ₁^M`.
- **Restriction:** `[H_Petri]|_{Δ₁} = 3ψ − λ − δ₁`. This is the class of the Weierstrass divisor on `M̄_{2,1}`.
- **Consistency with N3.** The local Wronskian computation finds the same divisor. So the interior hyperelliptic contact and the boundary Weierstrass contact are one divisor on `M̄₃`.

### 3.3 Wronskian as a first-jet evaluation determinant [derived]

`3⟨ω̄_M, Ō(P)⟩ − h_F(M) = Σ_p ord_p(Wr)·log p − Σ_v log‖Wr‖_v + (boundary)`.

### 3.4 Consistency check [derived]

`I − 2D = H_Petri − 2D₀`.

---

## 4. Step 3: extension to all of M₃

| Piece | Extends to |
|---|---|
| Petri-line identity for W | every genus-3 curve; on `H₃` the hyperelliptic discriminant term replaces `H_Petri` |
| Class `[H_Petri] = 9λ − δ₀ − 3δ₁` and its restriction to Δ₁ | all of `M̄₃` |
| Separating-node Wronskian (N3) | every separating degeneration |
| Completed-node algebra (N1) | Picard locus only; its pure-algebra lemmas hold for any `s` |

**The open inequality is unchanged:** `deg P̄ ≤ 2Δ − ¼δ + C`. Its finite side is the contact of the curve with the single divisor `H_Petri`.

### To check before use

- The pullback formulas behind the Δ₁ restriction.
- The Weierstrass divisor class `3ψ − λ − δ₁` on `M̄_{2,1}`.
- The relation `log‖j_ν‖ = ½·log‖χ′₁₈‖ + δ_F + const`.
- The integral form of `9λ = I + D` at `p = 2` and `p = 3`.
- A build of `LooseEnds`.

---

## 5. Changes on this branch after `bbc2402` (up to `bec75c9`)

- **N1 domain premise: closed [repo].**
  - Proved by `PicardNodeWeierstrass.completed_node_domain_of_complete` and `completed_node_domain_complete_local_pid` (`e6083dd`).
  - Hypotheses: `R` is a complete local PID, `s ≠ 0`, `s` lies in the maximal ideal, and `2 ≠ 0`.
  - The focused-check log `PICARD_NODE_WEIERSTRASS_2026-10-10.focused-check.txt` shows build OK, kernel pass, 52 declarations, and axioms `Quot.sound`, `propext`, `Classical.choice`.
  - Normality (integral closedness) of `SeriesNode s` is still open.
- **`LooseEnds` and the inventory are merged.**
  - `LooseEnds/*` and `CONDITIONAL_INVENTORY_2026-10-10.md` are now on this branch. Merge `69549de` joins `bbc2402` with the `claude/dazzling-hypatia-rr4nof` tip `f3d9597`.
  - There is still no focused-check log for `LooseEnds` in the repo.
  - The duplicate `completedBaseMap_injective` remains in both `LooseEnds/CompletedInjectivity.lean` and `PicardInvariantNormalization2/BaseInjection.lean`. The inventory keeps both and names the trunk version as canonical.
- **Contact normal form note: still not on this branch.** `PETRI_CONTACT_NORMAL_FORM_2026-10-10.md` is only on `codex/petri-contact-normal-form-20261010` (`4ed1cf1`).
- **Not rescanned.** `main` (now `f91f108`) and `muse-branch` (now `984b165`) have moved since the scan points above.
