# Note (30 October 2026): what is still missing for the Parshin target

**Status:** discussion note and assessment. It contains no new Lean theorem and changes no Lean source. Each claim carries one of these labels:

- **[derived]**: algebra carried out in this note.
- **[repo]**: read from a named repository record.
- **[literature]**: a published result quoted from memory and not re-read in this session.
- **[assessment]**: an opinion.

Nothing here shows that the conjecture is false or that the programme cannot work.

**Context:**
- `codex/parshin-branch` up to `e627c4ccb`, in particular `ADELIC_PARSHIN_REFINED_COMPARISON_AND_METRIC_BUDGET_2026-10-30.md`;
- the 25 October record `DISCUSSION_RECORD_2026-10-25_SWITCH_LINE_AND_TRANSLATION_BLOCKS.md`;
- the review `DISCUSSION_RECORD_2026-10-30_REVIEW_OF_THETA_HODGE_AND_ADELIC_NOTES.md` on this branch.

## Short answer

The target is an **upper bound on a global quantity**, the normalized Arakelov self-intersection w = ω̄²/d. It must be bounded by a **sum of local quantities**: B, the finite node thickness plus Σ_σ δ_F(X_σ), together with the field discriminant d_K.

Everything proved or imported so far is of one of three kinds:

1. **An identity.** The arithmetic Noether formula 12h_λ = w + B − 4g log 2π, which is DRR at the level of determinants.
2. **A lower bound.** w ≥ 0 (Faltings, Zhang).
3. **A local estimate.** The graph bound β_Γ ≤ ½ log τ(Γ), the Cais/Liu–Saito index, the asymptotics of δ_F, and the Wilms bounds at a single σ.

None of these can by itself give a global upper bound on w:
- the identity contains w, so using it alone is circular;
- the lower bound points the wrong way;
- the local estimates need a global principle that converts a sum of local data into a bound on the global term.

**That global principle is what is missing [assessment].**

Genus one is the control case. There w = 0 identically, so no global term remains, and Noether's formula alone gives the full-thickness bound.

## 1. The target, translated from function fields

**[derived]** Let V → B be a semistable fibration with fibre genus g, base genus b, and δ nodes in total. Then

- e(V) = (2g−2)(2b−2) + δ;
- K_V² = K²_{V/B} + 2(2g−2)(2b−2);
- 12 deg f_*ω_{V/B} = K²_{V/B} + δ.

Miyaoka–Yau, c₁² ≤ 3c₂, therefore becomes

  K²_{V/B} ≤ 3δ + (2g−2)(2b−2).

This is the shape of the canonical class inequality of Tan and Liu (**[literature]**).

Dictionary:
- K²_{V/B} ↔ w;
- δ ↔ B;
- 2b − 2 ↔ d_K, since the degree of ω_{O_K/ℤ} is log|D_K|.

So the project target w ≤ 3B + b·d_K + C is **arithmetic Miyaoka–Yau**, and the coefficient 3 is the 3 in c₁² ≤ 3c₂.

**[derived]** For a general coefficient, Noether's formula shows that w ≤ c₁B + … is equivalent to h_λ ≤ ((c₁+1)/12)·B + …. For c₁ = 3 the coefficient is 1/3, and for c₁ = 4 it is 5/12.

**Where the global term sits** (**[literature]**: S.-W. Zhang, Invent. Math. 2010; exact constants not re-checked). The admissible self-intersection is a multiple of the height of the Gross–Schoen cycle plus local φ- and ε-invariants. Up to local terms, the missing statement is therefore an upper bound on that global height by local data.

## 2. Why the function-field proofs do not transfer

Each function-field proof gets its global upper bound from structure that a base curve over a field has and Spec O_K lacks.

| Function-field proof | Global input used | Arithmetic status |
| --- | --- | --- |
| Yau / Miyaoka (coefficient 3) | Kähler–Einstein metric on V, or generic semipositivity of Ω¹_V via Frobenius | Ω_{X/ℤ} has generic rank 1, so there is no rank-two cotangent bundle; no arithmetic positivity theorem (**[repo]** 25 Oct, blocks 1 and 3) |
| Szpiro / Arakelov (Kodaira–Spencer) | Derivative of the period map along the base, plus Griffiths curvature | Ω_{K/ℚ} = 0, so the arithmetic Kodaira–Spencer map vanishes generically (**[repo]** v95 audit, as recorded in 25 Oct §5) |
| Parshin, Hodge plus localization | Two independent computations of dim H²_c(U): the Hodge side (contains p_g) and the topological side (contains b, s, g) | See below |

**The Hodge route.** Parshin's inequality comes from the same number having two descriptions. The Hodge side contains the quantity to be bounded. The topological side is the Euler characteristic of a local system, rank × χ(B°), which is independent of it.

In the arithmetic case the two sides measure different things:
- the Hodge side has a **size** analogue: theta sizes and h_λ;
- the étale side has a **rank** analogue: Tate's global Euler characteristic formula. Ranks do not see heights.

The known arithmetic formulas that do compute sizes are Hodge-side formulas (DRR, Noether), and they contain w and h_λ themselves. What is missing is an **independent computation of the size of the topological side**. This is gate H3, the bound on the ambient supported object, and it is the "hinge" named in the 25 Oct record. Theorem D.01 of the manuscript shows that no quotient-monotone height dimension supplies this bridge for free (**[repo]**).

**Caveat even in function fields** (**[repo]**, 25 Oct record; Parshin read in full there):
- Parshin's Hodge/localization proofs are for g = 1.
- For g ≥ 2 he uses BMY. His Remark 4 obtains only weaker coefficients from Hodge or Hirzebruch arguments, and the record's table lists the Hodge route at c₁ = 18.

A faithful arithmetic copy of the Hodge argument should therefore not be expected to reach c₁ = 3 (**[assessment]**).

## 3. Consequences for the current programme

- **Packages B–D are the budget, not the global step.** The graph bound, Cais/Liu–Saito, Wilms and de Jong are local or single-fibre inputs. Work packages B–D of the 30 October note organise them into the allowed budget, but cannot supply the global step.
- **Packages A and H3 are where the content lies.** Work package A must construct the Hodge-side object F. Gate H3 must give an independent size bound on the ambient object, and that is the missing global theorem (**[assessment]**).
- **The coefficient test assumes BMY strength.** The coefficient test of the 30 October note fixes c₁ = 3. The §6 archimedean coefficient 5/12 equals the c₁ = 4 budget (**[derived]**, Section 1). Measured against a realistic Hodge-route target it is not over budget. It is still not a result, because that example's target line brings in point heights.

## 4. What would count as real progress

The next step has to be a new global theorem, not further local bookkeeping. In order of realism (**[assessment]**):

1. **A family-specific bound.** w ≤ c₁B + b·d_K + C with *some* explicit c₁, even a large one, in a declared genus-three family where w is not already computed by other means. I am not aware of such a result; it should be checked against the literature.
2. **The missing hinge.** A computation of the size of the étale/Betti side that does not pass through h_λ or w. The 25 Oct record notes that the obvious candidates return to the Faltings height, so this needs a genuinely new idea.
3. **A substitute global positivity input,** replacing the Kähler–Einstein, Frobenius-semipositivity or Kodaira–Spencer input. The project has already tried and retired several such candidates: Soulé rank-two extensions, W < 3D, multipoint/Frey witnesses (**[repo]** `docs/Parshin/sources/iteration-twenty-six/recalibration.md`).
