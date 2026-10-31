# Note (31 October 2026): audit of the foundations, open-base and native de Rham notes

**Status:** audit and assessment. No new Lean theorem; no Lean source changed. Labels:

- **[checked]** verified in this session, by hand line by line or by running code;
- **[derived]** algebra written out in this note, using only the standard facts it names;
- **[repo]** read from a named repository file;
- **[assessment]** opinion.

**Audited commits, all on `codex/parshin-branch`:**

1. `9a4302313` — `FOUNDATIONAL_THETA_AFFINE_LERAY_AND_PARSHIN_PROOF_MAP_2026-10-31.md`. A re-reading of the July manuscripts (higher theta channels, large-twist vanishing, iteration-67 arithmetic Leray), with two remaining obligations: (A) a Hodge-to-supported comparison and (B) an independent bound on the size of the supported object.
2. `856ae9f4b` — `OPEN_BASE_S_ADELIC_COMPLETION_AND_THETA_TRACE_2026-10-31.md`, with `open_base_research/open_base_checks.py` and its summary. The open object is the derived inverse limit of 𝒞(𝔞ⁿP), with solenoid cohomology G_Σ(M). The uncut Gaussian trace diverges, finite cutoffs give back the old theta values, and the renormalized finite part is the original determinant degree.
3. `77fed6c25` — `NATIVE_DE_RHAM_CANDIDATE_AND_PARSHIN_ENDPOINT_TEST_2026-10-31.md`, with `native_de_rham_research/de_rham_candidate_checks.py` and its summary. The object is the R-linear complex [O_X → ω] with Cais's integral Hodge extension 0 → Λ → H → F → 0. Compact degrees are 1, 2, 3. The four theta rows (c, c+a, c+a, c), with a = h⁰_θ(H), have zero Euler sum and no bound on a.

## Summary

The constructions are correct except for one convention error, in the first note's (2.1). Both scripts reproduce their published output.

All three notes arrive at the same missing estimate:

- the first note's obligation (B);
- the second note's finite part, which equals the determinant degree;
- the third note's endpoint a = h⁰_θ(H) ≥ h⁰_θ(Λ).

Section 3 gives a function-field dictionary for the two native objects. It suggests why any object of this coherent kind reproduces the height as its endpoint term. The missing ingredient is an operator along the base that replaces the Gauss–Manin connection **[assessment]**.

## 1. Verification

**Scripts [checked].** Both ran and printed `all_checks_passed`. Their SHA-256 values equal those recorded in the notes' `verification_summary.json`:

| Script | Cases | SHA-256 |
| --- | ---: | --- |
| `open_base_checks.py` | 1,241 | `323e98b5cfd1275070a6c4836fe6907357b891efbcc98cbdb8fecdf2f8df3e05` |
| `de_rham_candidate_checks.py` | 73 | `1ab850abd197d33d6fbaab3b343b27e58fd67285c277d680f0e5dd70d5d79bbe` |

**By hand, correct [checked]:**

- **First note:** the base-metric scaling example (5.1), h¹_θ(M_t) = t + o(1).
- **Second note:**
  - Prop. 3.1, including the solenoid identity (ℝ ⊕ ℚ_p)/ℤ[1/p] ≅ (ℝ ⊕ ℤ_p)/ℤ.
  - The derived inverse limit (5.2), using R lim 𝔞ⁿP ≃ Fib(P → P̂_Σ).
  - Theorem 6.1, and the divergence (7.1)–(7.3), including Z_n(1) = pⁿ Σ_k exp(−π p²ⁿ k²).
  - The torsion example of §8.3. For [ℤ →p ℤ] the transition maps on H¹ are zero, yet the limit is acyclic.
  - The Euler slope (9.1)–(9.2).
- **Third note:**
  - The hypercohomology computation (3.1).
  - The corrected Betti count b²_c(U) = 1 + 2g(2b+s−2) + m, including the trivial-family check over 𝔸¹.
  - The four rows (6.3)–(6.4) and their Euler sum (2g−2) n log N.
  - The limits (7.1)–(7.4).
  - The Gram example of §8.1, where Θ = √y·θ(y)².
  - The node cokernel A/(x, y) ≅ R/(πᵐ) in (8.1).

## 2. One error: the first note's (2.1), third line

The first note states that after large-twist vanishing,

  h¹_θ(X, L̄^{⊗N}) = log #H¹(X, L^{⊗N})_tors.

Under the project's definition T.04, h¹_θ = h⁰_θ(A^#) + h⁰_θ(F) + log #T (**[repo]** `RequestProject/Lattice/ThetaRows.lean`, `thetaH1`; `zhou_arithmetic_cohomology.tex`, eq. (theta1)).

When F = 0 this becomes h⁰_θ(A^#) + log #T, and h⁰_θ(A^#) > 0 whenever A = H⁰(X, L^{⊗N}) ≠ 0 **[checked]**. The consolidated manuscript (line 905) explicitly says the claim that higher theta rows vanish once algebraic H¹ vanishes is false for exactly this reason **[repo]**.

**Correction:** h¹_θ = h⁰_θ(A^#) + log #T. The first term tends to zero only along ample rays, under hypotheses of type V.04.

## 3. Function-field dictionary for the native objects

In each item below, the function-field statements are standard facts and the algebra is **[derived]**; the conclusions are **[assessment]**.

**3.1 The open object (second note).** Its analogue for a semistable fibration Y → B is coherent compactly supported cohomology of U = f⁻¹(B°). By coherent duality, this is dual to H⁰(U, K_U) (compare (6.3) of the second note).

Since U lies over the affine curve B° and f_*K is a nonzero vector bundle there, H⁰(U, K_U) = H⁰(B°, f_*K) is infinite-dimensional. The divergence of the uncut theta trace (Theorem 7.1) is the arithmetic counterpart of this infinite dimensionality. In function fields, cutting off coherent compact support does not produce Parshin's finite Betti group H²_c(U, ℂ).

**3.2 The de Rham object (third note).** Its analogue is RΓ(Y, Ω^•_{Y/B}), which is coherent cohomology on B of the de Rham bundle ℋ = R¹f_*Ω^•_{Y/B} (with its canonical extension at bad fibres). This ignores the Gauss–Manin connection.

Using ℋ ≅ ℋ^∨ (polarization), Serre duality on B, f_*ω_{Y/B} ⊂ ℋ, and f_*K_Y = f_*ω_{Y/B} ⊗ ω_B:

  h¹(B, ℋ) = h⁰(B, ℋ ⊗ ω_B) ≥ h⁰(B, f_*ω_{Y/B} ⊗ ω_B) = p_g(Y).

So the analogue of the third note's middle object already contains p_g, the quantity Parshin bounds. This mirrors a = h⁰_θ(H) ≥ h⁰_θ(Λ).

**3.3 Parshin's object.** Parshin bounds Betti cohomology of the local system, H¹_c(B°, V), whose dimension 2g(2b+s−2) + m does not involve p_g.

Algebraically (Deligne's comparison), this is de Rham cohomology of the Gauss–Manin connection ∇ : ℋ → ℋ ⊗ Ω¹_B(log S). The invariant-section term m ≤ 2g, which the third note correctly isolates as the missing endpoint, counts ∇-flat sections.

**3.4 Consequence [assessment].** What is missing is an operator along the base that plays the role of ∇.

- **No connection on the base.** Over Spec O_K, Ω¹_{O_K/ℤ} is torsion, supported at the ramified primes. No such operator exists generically. This is the same obstruction as the arithmetic Kodaira–Spencer problem recorded in `DISCUSSION_RECORD_2026-10-25_SWITCH_LINE_AND_TRANSLATION_BLOCKS.md` §5 (v95: Ω_{K/ℚ} = 0) **[repo]**.
- **No metric on the étale side.** The étale local system has the topology but no metric (§10 of the third note).

The gap is therefore an object that is both local-system-like, so that invariant sections are bounded by rank, and metrized, so that its size is meaningful. By this dictionary, further native coherent constructions (twists, completions, relative de Rham) are expected to reproduce the height as their endpoint term.

This is not a proof that no such object exists.

## 4. What is genuinely useful [assessment]

- **Second note:** it repairs the open-base topology inside the original theory. Cofinality settles the D-versus-2D objection raised in `NOTE_2026-10-31_AUDIT_OF_PRICE_AND_VERTICAL_LOCALIZATION_NOTES.md` at the level of the limit. It also explains exactly why an uncut theta trace cannot be used.
- **Third note:**
  - a concrete integral Hodge extension, built from Cais;
  - the correct compact degrees and duality shift;
  - β_n → 0;
  - a sharp statement of which term carries the height. Its refinement of Parshin's Betti count, including the invariant-section term m, is a useful regression.
- **First note:** its obligation ledger, (A) plus (B) with a tautology test, is the right form for future proposals.

## 5. Recommendations

1. **Fix (2.1)** of the first note so that it keeps the h⁰_θ(A^#) term.
2. **Screen candidates by their function-field analogue.** If the analogue is coherent cohomology of ℋ, or coherent compact support on U, expect the height to reappear as the endpoint. If it is ∇-cohomology, or another operation that bounds flat sections by rank, the candidate is worth building.
3. **Keep the genus-one compatibility check** of `NOTE_2026-10-31_AUDIT_OF_PRICE_AND_VERTICAL_LOCALIZATION_NOTES.md` §5 for any proposed bound.
