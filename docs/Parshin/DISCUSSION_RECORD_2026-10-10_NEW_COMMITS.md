# Scan record, 2026-10-10 (second pass): new commits, three-step exercise

> **Target correction (see `DISCUSSION_RECORD_2026-10-10_FOURTH_SCAN.md`, §2.1).** Where this file says "BMY(3)", it means target (B): W ≤ 3Δ + C, equivalently H ≤ 2Δ₀ + log‖j_ν‖ − ¼δ_F + C. The repo's Picard theorem, `PicardGeneralMechanism.signed_defect` and `DoubleConicCompensation.target_iff` use target (T): W ≤ 3(Δ + δ_F) + C, equivalently H ≤ 2Δ₀ + 2δ_F + log‖j_ν‖ + C. (B) implies (T) when δ_F is bounded below.

This record follows `DISCUSSION_RECORD_2026-10-10.md`. It covers the commits that landed after that record's scan points and applies the same three steps:

1. mechanisms;
2. Deligne-pairing forms;
3. extension to all of M₃.

No Lean code is added.

**Status tags** (as in the first record):

- **[repo]** cites a module or report; kernel status is whatever its focused-check log says.
- **[note]** is a paper-level research note on a side branch.
- **[derived]** was derived here and is not machine-checked.

**Scan points.**

- `codex/parshin-ramification` at `32c3fd0`.
- `main` at `0c7c783`.
- `muse-branch` at `67391bd`.
- `claude/dazzling-hypatia-rr4nof` at `e10c10b`.
- Side branches `codex/petri-contact-normal-form-20261010` (`4ed1cf1`), `codex/petri-wronskian-boundary-20261010` (`7c0cee2`), `codex/picard-general-petri-excess-audit-20261010` (`f73c9fa`) and `codex/picard-mu3-normalization-closure-20261009` (`db89c6a`).

---

## 0. What was scanned

| Location | Commits | Content | Check status |
|---|---|---|---|
| `codex/parshin-ramification` | `a90fde7`, `954997e`, `77a523e`, `f2b483d`, `12295d5`, `bd6e283`, `46592e6`, `cead65c`, `a50aaaa` | Completed Picard node algebra (7 commits); general Petri excess (`f2b483d`); Petri Wronskian boundary (`a50aaaa`) | 6 focused-check logs: build OK, kernel pass, axioms `propext`, `Quot.sound`, `Classical.choice` only |
| `codex/picard-mu3-normalization-closure-20261009` | `db89c6a` | Note: the completed Kummer cover equals its toric normalization; conductor s⁴ | note; archived on trunk as `PICARD_MU3_COMPLETED_NORMALIZATION.md` |
| `codex/picard-general-petri-excess-audit-20261010` | `f73c9fa` | Note: Petri determinant on any genus-3 family; K ≅ λ₂ ⊗ λ⁻¹; 9λ = I + D | note; archived on trunk |
| `codex/petri-wronskian-boundary-20261010` | `7c0cee2` | Note: at a separating node det ν = s²·h, h ≡ unit·Wr_M(P) mod π | note; archived on trunk with `a50aaaa` |
| `codex/petri-contact-normal-form-20261010` | `bda0a24`, `4ed1cf1` | Note: det ν = u·s²·τ on the versal base; arcs give I − 2D_sep = m for any m | note; **not** on trunk |
| `main` | `0c7c783` | Universal Weierstrass cubic: standard grading, `GradedRing`, monic flat charts; `StableFamily` conditional on H1–H6 | commit message claims a build; no receipt in the repo |
| `muse-branch` | `67391bd` (on top of `0c7c783`) | Scalar Laplacian: spectral resolution from `ScalarGreenOperatorCore` | commit message claims a build; no receipt |
| `claude/dazzling-hypatia-rr4nof` | `5dfbeec`, `744b526`, `3b0ed7a`, `589e328`, `02d4987`, `e10c10b` plus merges | `LooseEnds/*` (DVR ord = valuation, Petri Nakayama, Plücker counting, ledger relations, conductor complement, completed base/cover injectivity); `CONDITIONAL_INVENTORY_2026-10-10.md` | no focused-check logs; `LooseEnds` is **not** on trunk |

**Duplicate.** The completed base-map injectivity over any commutative ring is proved twice: `PicardInvariantNormalization2.BaseInjection` on the trunk (`954997e`) and `LooseEnds.CompletedInjectivity.completedBaseMap_injective` (`3b0ed7a`).

---

## 1. Step 1: mechanisms in the new commits

### N1. Completed Picard node (trunk; LooseEnds)

All of the following are kernel-checked [repo] unless marked otherwise.

- **Base injection.** `completedBaseMap : SeriesNode(s³) → SeriesNode(s)`, z ↦ U³, q ↦ V³, is injective over every commutative ring. The proof uses three cube slices with coefficients 1, s, s².
- **Regularity.** U and V are left-regular in `SeriesNode s` when s is left-regular. For a domain R and s ≠ 0, the ambient UV − s is left-regular.
- **Grading.** There is an actual ℤ/3 character grading on `SeriesNode s` over any commutative ring, with no root of unity needed. Its degree-0 part equals the base image ≅ `SeriesNode(s³)`.
- **Cover injection.** `completed_cover_injective` holds, with γ a unit of the base and s left-regular.
- **Conductor.** s⁴·`SeriesNode s` lies in the image of the cover, and s⁴ annihilates the image quotient. No domain, normality or grading hypothesis is used.
- **Quadratic coordinates.** Under T = U + V, `SeriesNode s ≅ R[[T,V]]/(V² − TV + s)`. Also R[[T,V]] ≃ R[[T]][[V]]. T² − 4s is a nonsquare over a local domain, and the generic quadratic root algebra is a domain.
- **Open:** that `SeriesNode(πⁿ)` is a domain and integrally closed (via Weierstrass division); the global normalization atlas; the Hensel construction of γ.

### N2. Petri excess for general genus-3 families (trunk `f2b483d`, `a50aaaa`; notes)

- **Class identity** [repo] `grr_class_relation`: in any ℚ-module, 12λ = κ + D, 12λ₂ = 13κ + D and I = λ₂ − 4λ imply 9λ = I + D. The GRR inputs are premises.
- **Signed defect** [repo] `signed_defect`: 3W = 4I + D − log Ψ + c implies W − 3(D+δ) = (4/3)(I − 2D) − log Ψ/3 − 3δ + c/3. `smooth_contact_obstruction` shows that I ≤ 2D fails when D = 0 and I > 0.
- **Hyperelliptic kernel** [repo] `hyperelliptic_products_not_injective`: e₀e₂ − e₁² lies in the kernel of the product map.
- **Generic nonseparating node** [repo] `quartic_no_quadratic` supports the note's claim that the Petri map is an isomorphism there.
- **Petri residual** [note]: H_Petri := I − 2D₁, with class 9λ − D₀ − 3D₁. Hence I − 2D = H_Petri − 2D₀.
- **Separating node, genus 2 + genus 1** [repo `PetriWronskianBoundary` for the local algebra; note for the geometry].
  - The principal-part map R[[u]] → R² is surjective with kernel u²·R[[u]].
  - `wronskian_common_factor`: Wr(ab, ac) = a₀²·Wr(b, c).
  - `boundaryPacket_det` = s²·det(O)·a₀²·Wr.
  - `branchWronskian`: the Wronskian is 2u·b² at a branch point, so it has order exactly 1.
  - Geometric reading (note): det ν = s²·h with h ≡ unit·Wr_M(P) mod π. The length is 2n when P is not a Weierstrass point and at least 2n + 1 when it is.
- **Contact normal form** [note, not on trunk]. On a framed versal base at M ∪_P E with P a Weierstrass point, det ν = u·s²·τ. On the arc s = πⁿ, τ = a·π^m, the Petri cokernel has length 2n + m, so I − 2D_sep = m. With n = 1 and m arbitrary, no bound I ≤ c·D_sep + C can be local.
- **Integral Deligne-pairing identity** [note]: K := ⟨ω,ω⟩ ≅ λ₂ ⊗ λ⁻¹. The Petri map gives j_ν : λ³ → K with div(j_ν) = I. Hence K ≅ λ³ ⊗ O(I).
- **LooseEnds** [unaudited branch]:
  - DVR `Ring.ord` equals the valuation;
  - the Petri cokernel has length 2·v(s);
  - surjectivity mod the maximal ideal implies cokernel length 0;
  - ledger equivalences (N) ∧ (DP) ⇒ (M), and permutations;
  - `direct_section_defect` from 3W = 4H + D₀ + 9D₁ − log Ψ.

### N3. Universal Weierstrass cubic (`main` `0c7c783`)

- The standard ℕ-grading on `RUniv[X,Y,Z]`, a `GradedRing` instance, and degree-3 homogeneity of W.
- Both affine charts are `AdjoinRoot` of monic polynomials, hence free and flat over `RUniv`.
- `StableFamily` is conditional on H1–H6: graded quotient, properness, fibre dimension, and others.

### N4. Scalar Laplacian (`muse-branch` `67391bd`)

From `ScalarGreenOperatorCore` (G compact, symmetric and positive; constants in the kernel; infinite nonzero spectrum; probability volume with null points) it derives:

- positive eigenvalues tending to 0;
- an orthonormal eigenbasis;
- `scalarGreenSpectralDataExists_of_core`.

The analytic core itself is an input.

### N5. Conductor complement (LooseEnds)

- R_p + d_p = log p (+ wild part), as exact identities.
- `parshin_defect_balanced` and `local_barrier`.

### N6. Prym index cardinality (LooseEnds)

The 63 nonzero points of (ℤ/2)⁶; rank 189 given 3-dimensional blocks.

---

## 2. Step 2: Deligne-pairing forms

Conventions as in the first record: h = h_F, W = ⟨ω̄,ω̄⟩, Δ = Δ₀ + Δ₁, δ = δ_F, and 12h = W + Δ + δ − 12 log 2π in genus 3.

### 2.1 N2 is the Petri line P = λ₂ ⊗ λ⁻⁴ = K ⊗ λ⁻³ of the first record (§6.2)

The degree of P̄ can be computed two ways:

- **Deligne pairing:** deg P̄ = W − 3h = ¾W − ¼(Δ + δ) + const.
- **Section j_ν:** deg P̄ = ord(j_ν) − log‖j_ν‖ = H_Petri + 2Δ₁ − log‖j_ν‖.

Equating the two [derived]:

  **W = (4/3)·H_Petri + (1/3)Δ₀ + 3Δ₁ + (1/3)δ − (4/3)·log‖j_ν‖ + const.**

The finite coefficients (4/3, 1/3, 3) are those of the χ₁₈ identity in `Horikawa/Results.intrinsic_from_local`. They come from the Petri line alone, without de Jong's divisor formula, and agree with the trunk's `signed_defect` and LooseEnds' `direct_section_defect`.

**Predicted archimedean relation [derived].** Comparing with Φ∞ = 12 log 2π − δ − (2/3) log‖χ′₁₈‖ gives

  log‖j_ν‖ = ½·log‖χ′₁₈‖ + δ_F + const

(Arakelov metric on K, Faltings/Hodge metric on λ). This is a concrete check of how the two metrics compare.

### 2.2 H_Petri on M̄₃, and its restriction to the separating boundary

**Class.** [H_Petri] = 9λ − δ₀ − 3δ₁, which is [H₃].

**Restriction [derived].** Pull back along ξ : M̄_{2,1} × M̄_{1,1} → Δ₁ ⊂ M̄₃. The pullback formulas are:

- ξ*λ = λ_M + λ_E;
- ξ*δ₀ = δ₀^M + δ₀^E;
- ξ*δ₁ = −ψ_P − ψ_Q + δ₁^M.

The two sides:

- **Elliptic side:** 9λ_E − δ₀^E + 3ψ_Q = 9λ_E − 12λ_E + 3λ_E = 0, using 12λ_E = δ₀^E and ψ_Q = λ_E on M̄_{1,1}.
- **Genus-2 side:** 9λ_M − δ₀^M + 3ψ_P − 3δ₁^M = −λ_M + 3ψ_P − δ₁^M, using 10λ = δ₀ + 2δ₁ pulled back to M̄_{2,1}.

So **[H_Petri]|_{Δ₁} = 3ψ − λ − δ₁**, which is the class of the Weierstrass divisor on M̄_{2,1}.

This matches the local result in `PetriWronskianBoundary` and the Wronskian note: the leading coefficient cuts out the Weierstrass attachment divisor with multiplicity one. The interior contact Hyp and the boundary Weierstrass contact are therefore two restrictions of one divisor H_Petri on M̄₃.

**The Wronskian is an evaluation determinant [derived].** First-jet evaluation H⁰(K_M) → J¹_P(K_M) has determinant λ_M⁻¹ ⊗ (P*ω)^{⊗3}, a section of 3ψ − λ. In Deligne-pairing terms:

  **3·⟨ω̄_M, Ō(P)⟩ − h_F(M) = Σ_p ord_p(Wr)·log p − Σ_σ log‖Wr‖_σ + (δ₁-boundary term),**

with ⟨ω̄_M, Ō(P)⟩ = h_ω(P) = −⟨Ō(P), Ō(P)⟩ by adjunction. This is the one-point first-jet case of the evaluation identity in §5.5 of the first record. The `jet_comparison` appendix in the original multipoint work gives the archimedean bound for the same object.

### 2.3 Contact normal form in Deligne-pairing terms [note, derived reading]

At a prime p where an arc has s = πⁿ and τ = π^m:

- the finite part of H_Petri is m·log p;
- the finite part of Δ₁ is n·log p.

So the counting function N_{H_Petri}(x) can exceed 2Δ₁ by any amount at a single prime. Any bound on deg P̄ (first record, §6.2) must pair this finite contact with the archimedean term log‖j_ν‖ or with other primes.

### 2.4 N1 is a local term of the cyclic-cover projection formula (first record, §5.4) [derived reading]

At a tame Picard node:

- The quotient node is zq = s³, with local intersection 3n against the boundary; the cover node is UV = s, with intersection n. This is the projection formula ⟨f*L, f*M⟩ = 3⟨L, M⟩ applied to the boundary contribution.
- The normalization quotient (cover image inside S) is annihilated by s⁴. This bounds the local difference between λ of the normalized model and λ of the naive cover model, which is the correction term §5.4 left open.

### 2.5 N3 and N4

- **N3** supplies the genus-1 relation 12λ_E = δ₀^E used on the elliptic side of §2.2. That relation holds on every separating degeneration, since every point of Δ₁ has an elliptic tail.
- **N4** feeds the archimedean Green function G(P,Q), the archimedean part of ⟨Ō(P), Ō(Q)⟩. It is conditional on `ScalarGreenOperatorCore`.

---

## 3. Step 3: which new pieces extend to all of M₃

| Piece | Holds on | All of M₃? |
|---|---|---|
| 9λ = I + D (`grr_class_relation`) | every stable genus-3 family whose generic fibre is not hyperelliptic (where I is defined); the line-level form deg P̄ = W − 3h holds on all of M̄₃ | line form yes; divisor form off H₃ |
| W = (4/3)H_Petri + Δ₀/3 + 3Δ₁ + δ/3 − (4/3) log‖j_ν‖ (§2.1) | every curve whose generic fibre is not hyperelliptic; on H₃ the Petri section is identically 0, so use the hyperelliptic discriminant (first record, §6.3) | jointly yes, as an identity |
| [H_Petri] = 9λ − δ₀ − 3δ₁ and its restriction to Δ₁ = Weierstrass divisor (§2.2) | all of M̄₃ at class level: interior = H₃; Δ₁ = Weierstrass attachments; generic Δ₀ = no contribution | yes (class level) |
| Separating-node Wronskian (`PetriWronskianBoundary`) | every separating degeneration, since in genus 3 a separating node is always genus 2 + genus 1 | covers all of Δ₁; not the interior and not multi-node Δ₀ strata |
| Contact normal form | every point of Δ₁ where the attachment is a Weierstrass point | local statement at those points; shows I − 2D₁ has no local bound there |
| Hyperelliptic kernel e₀e₂ − e₁² | every hyperelliptic curve | yes (it is why the Petri section vanishes on H₃) |
| Completed node algebra N1 | nodes of the form UV = s mapping to zq = s³ (cyclic triple covers) | no: only the Picard locus (dim 2). The pure-algebra lemmas (base injection, grading, conductor) hold for any s |
| Weierstrass cubic N3 | M̄_{1,1} | used on every elliptic tail in Δ₁ |
| Scalar Laplacian N4 | every compact Riemann surface, given the core | yes, once the core is proved |
| Conductor complement N5, ledger relations | every curve (bookkeeping) | yes |

**Still open on all of M₃ (unchanged):** deg P̄ ≤ 2Δ − ¼δ + C. With the new material, its finite side is the contact of x with one divisor H_Petri ⊂ M̄₃: hyperelliptic contact in the interior, Weierstrass-attachment contact on Δ₁. The contact normal form shows this contact has no local bound at Weierstrass attachments, just as the iteration-28 family showed for smooth hyperelliptic reduction.

---

## 4. Consistency notes

1. The audit note writes the obstruction as I − 2D. The Wronskian note writes H_Petri = I − 2D₁. They agree: I − 2D = H_Petri − 2D₀. This is the first record's Hyp − 2Δ₀, with Hyp replaced by H_Petri, which also carries the Δ₁ (Weierstrass) part.
2. `direct_section_defect` (3W = 4H + D₀ + 9D₁ − log Ψ) and `signed_defect` (3W = 4I + D − log Ψ + c) are the same identity under I = H + 2D₁, D = D₀ + D₁.
3. The class restriction in §2.2 and the local Wronskian computation are independent derivations of the same divisor on Δ₁.

---

## 5. To verify before use

- The pullback formulas used in §2.2: ξ*δ₁ = −ψ_P − ψ_Q + δ₁^M, and the identification of δ₁^M on M̄_{2,1} (there is a single compact-type boundary divisor in M̄_{2,1}).
- The Weierstrass divisor class 3ψ − λ − δ₁ on M̄_{2,1}, which is the g = 2 case of the formula W = −λ + C(g+1,2)·ψ − Σ_i C(g−i+1,2)·δ_i.
- The archimedean relation log‖j_ν‖ = ½ log‖χ′₁₈‖ + δ_F + const and its constant.
- The integral version of 9λ = I + D at p = 2 and p = 3 (the audit flags normalization factors there).
- That `LooseEnds` builds; there is no receipt on its branch.

---

## 6. Concrete next steps

1. Prove the §2.2 restriction in Lean at class level from the three pullback formulas plus 10λ = δ₀ + 2δ₁ and 12λ_E = δ₀^E, all as explicit premises in the style of `grr_class_relation`.
2. Connect `PetriWronskianBoundary.boundaryPacket_det` with `grr_class_relation`: state ord(j_ν) = 2·ord(s) + ord(Wr) at a separating node, with the geometric identification as a named input.
3. Remove the duplicate base-injection proof, or record that the two proofs are equivalent, before merging `LooseEnds`. Run a focused check on `LooseEnds`.
4. Test the archimedean relation in §2.1 on the Picard family, where both ‖χ′₁₈‖ and the Petri-line norm are explicit (`Σ = 3⁻¹⁸Δ²Ω⁹`).
