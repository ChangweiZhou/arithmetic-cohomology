# Discussion record (30 October 2026): review of the 29 October theta-Hodge and adelic Parshin notes

**Status:** a discussion record and assessment. It contains no new Lean theorem and changes no Lean source. Every statement below has a label:

- **[checked]**: verified in this session, by running a script or by checking a proof line by line by hand.
- **[repo]**: read directly from repository source, with the file named.
- **[literature]**: a published result quoted from memory and not re-read in this session. Check it against the source before anyone relies on it.
- **[assessment]**: an opinion or recommendation, not a theorem.

The record also includes a correction. During the discussion I made a claim about the archimedean place, and it was wrong. Section 4 states what was wrong and replaces it.

## 1. What was reviewed

On `codex/parshin-branch`, the eight commits after `ae8bd7026` (25 October discussion record) up to `218632c7f` are documentation and scripts only. They change no Lean code:

| Commit(s) | File |
| --- | --- |
| `dd70a70df` | `docs/Parshin/THETA_HODGE_LOCALIZATION_RESEARCH_NOTE_2026-10-29.md` |
| `55a56c55d`, `8dd5ad848`, `20219bc67` | `THETA_HODGE_RESEARCH_FINDINGS_2026-10-29.md`, `theta_hodge_research/elliptic_theta_checks.py`, `elliptic_theta_results.json` |
| `aa29898d4`, `3bfa05bc8`, `598f891da`, `218632c7f` | `ADELIC_PARSHIN_CONSTRUCTION_AND_SKELETAL_BOUND_2026-10-29.md`, `adelic_parshin_research/graph_theta_checks.py`, `graph_theta_results.json`, `MANIFEST.json` |

Content in brief:

1. **The localization note.** It splits Parshin's Hodge argument into two parts: (a) lifting the extreme Hodge sector into compact support, and (b) an independent bound on that ambient compact-support object. Dimension is replaced by the exact identity h_θ(W) = h_θ(E) − h_θ(N) + β_q, with β_q ≥ 0. The note then sets acceptance gates H0–H6.
2. **The findings note.** Its contents:
   - It proposes the Cais dualizing de Rham lattice H_ω ⊇ H_Ω as the geometric object. For regular semistable models, the Cais and Liu–Saito index equals the representation conductor.
   - It derives the comparison 0 ≤ h_θ(H_ω) − h_θ(H_Ω) ≤ log N𝔣.
   - It computes the I_m fibre: the m − 1 node terms are retained in H¹(Ω¹)_tors.
   - Using Bost–Künnemann, it derives the elliptic inequality 2h_λ + s(E_Hdg) ≤ B + δ_K − log 2. An upper height bound would therefore need a *lower* bound on the extension size s.
   - It computes β for the marked elliptic period lattice.
3. **The adelic note.** Its contents:
   - It reuses the v90 Artin–Verdier/Selmer complexes.
   - It lists p-adic and analytic donors: Hyodo–Kato, Déglise–Nizioł compact-support syntomic comparison, Česnavičius–Koshikawa A_inf, Besser–Zerbes, Baker–Rabinoff.
   - It gives the arithmetic-square descent C_ad(P) ≃ Fib(P → P_∞).
   - It proves a new graph theorem: β_Γ(t) ≤ ½ log τ(Γ), where τ(Γ) is the spanning-tree count. The bound is uniform in all edge lengths and all t > 0.

## 2. Verification performed

- **[checked]** Both scripts ran (Python 3, sympy, mpmath, numpy installed locally). `graph_theta_checks.py` printed `exact_cases: 21, numerical_cases: 42, all_passed: true`. `elliptic_theta_checks.py` reproduced the table in the findings note, for example y = 2: β = 2.76918867992e−5 against the bound 2.76918871599e−5. Its maximum analytic truncation bound was about 9.6e−171. Their floating-point parts are not interval-certified, and the notes say so themselves.
- **[checked]** The proof of the graph theorem, by hand, step by step:
  - Pairing n with −n gives Θ_E ≥ Θ_N·Θ_{R_T}.
  - Q ≤ R_T, because the quotient norm is a minimum over lifts.
  - Poisson summation and R_T⁻¹ ≤ Q⁻¹ give Θ_Q/Θ_{R_T} ≤ (det R_T / det Q)^{1/2}.
  - R_T = A_T^{−T} D_T A_T^{−1}, so det R_T = ∏_{e∈T} l_e.
  - The weighted matrix-tree theorem gives det Q⁻¹ = Σ_{T'} ∏_{e∈T'} l_e⁻¹.
  - The ratio is therefore Σw / w(T) ≤ τ(Γ) when T maximizes w.
  
  I found no gap. The proof has not been checked in Lean.

## 3. Assessment of the p-adic Hodge / adelic proposals

**[assessment]** The notes are careful and say plainly what is not proved. The specific observations:

1. **What the p-adic results contribute.** At finite places, the comparison terms identified so far are already controlled within the allowed thickness budget:
   - the finite-index comparison is at most log N𝔣 (Cais and Liu–Saito, as cited in the findings note; **[literature]**);
   - the skeletal lifting defect is at most ½ log τ(Γ_v) (**[checked]**, Section 2).
   
   The heavy p-adic comparison theorems (A_inf, syntomic) refine these finite-place terms. They say nothing about the archimedean place.
2. **What is enough for curves.** The integral facts needed so far are much more elementary: Cais's lattices, Liu–Saito, and SGA7/Raynaud (Néron models, the monodromy pairing, Grothendieck's orthogonality theorem). In Lean, a large p-adic comparison theorem could only enter as an assumed hypothesis. That is the pattern the notes themselves warn against: putting the desired estimate in as a structure field.
3. **Recommendation.** Keep the p-adic and syntomic results as literature context, off the critical path.
4. **The most solid new item is the graph theorem.** It is elementary, correct and uniform in thickness, and it fits the existing `RequestProject/Lattice/GaussianQuotient.lean` together with a matrix-tree theorem. As the adelic note says (bridge test), it controls only the lifting part of gate H2, not the ambient size.
5. **The most useful conceptual point is the sign observation from Bost–Künnemann.** A cheap test follows from it: compute s(E_Hdg) explicitly for a concrete semistable elliptic family, and see how it depends on τ_σ and on the finite data.
6. **The adelic descent C_ad(P) ≃ Fib(P → P_∞)** is the standard arithmetic square. It is correct and useful bookkeeping, but it adds no new estimate.
7. **Housekeeping.**
   - The 29 October notes were pushed one file per commit, with repeated identical commit messages.
   - The status lines of the findings and adelic notes say that no repository files were changed, yet the notes are now committed. Those status lines should be reworded.

## 4. Correction: the archimedean place does measure degeneration

### 4.1 What was wrong

In the discussion I said two things:

- a curve that is close to degenerate at an archimedean place "does not show up" in any boundary term;
- the archimedean part of the height "sits outside the localization mechanism".

**This is false.** I withdraw it, together with the verdict built on it, namely that the programme "fails again" and is "essentially the Szpiro problem".

The archimedean fibres X_σ are smooth, but how far they are from degeneration is measured by Faltings's invariant δ(X_σ). By the bosonization formulas, δ(X_σ) is also expressible through analytic torsion and the Quillen metric.

### 4.2 Correct statements

- **Genus one** (**[checked]** for the asymptotic expansion; **[literature]** Faltings 1984 for the formula). The formula is δ(E_τ) = −log((Im τ)⁶ |Δ(τ)|) − 8 log 2π, where Δ(τ) = q ∏(1 − qⁿ)²⁴. Here only the dependence on τ matters, not the normalizing constant. The expansion follows directly from the product formula:

    −log((Im τ)⁶ |Δ(τ)|) = 2π Im τ − 6 log Im τ + O(e^{−2π Im τ}) = −log|q| − 6 log Im τ + O(|q|).

  So δ(X_σ) grows like −log|q_σ|. This is the archimedean counterpart of the thickness term m·log Nv of an I_m fibre.
- **Degenerating families in genus g** (**[literature]**: Jorgenson 1990 and Wentworth 1991 for the full asymptotics; Faltings 2021 p.83 for the coefficient). For a degeneration to one non-separating node, with parameter t:

    δ(X_t) = −((4g−1)/(3g))·log|t| − 6 log(−log|t|) + O(1).

  In genus one this agrees with the formula above, since (4g−1)/(3g) = 1 and −log|q| = 2π Im τ.

  For a separating node splitting the curve into genera g₁ + g₂ = g, the leading term recalled from Wentworth is −(4g₁g₂/g)·log|t|. I did not re-read this in this session.
- **What the repository has** (**[repo]**). The repository formalizes part of this, but does not identify the archimedean term with Faltings's δ:
  - `RequestProject/Faltings/OneLoopDelta.lean` proves the formal one-loop coefficient (4g−1)/(3g) and the −6 log det Y term. It states explicitly that the analytic estimate det Y ~ c·s, and the bounded-error asymptotics of the actual δ, are *not* proved.
  - `RequestProject/Archimedean/WentworthConstants*.lean` and `DeligneConstant*.lean` prove constant-level identities for Wentworth's bosonization constants and Jorgenson's evaluation of Deligne's constant, including `faltings_delta_formula`, from named analytic hypotheses.
  - `RequestProject/Faltings/Calculus/NoetherReverse.lean` states that it does **not** identify the residual archimedean term with Faltings's δ.
  
  So it would be wrong to say that the repository "already formalizes" the archimedean degeneration measure. It has substantial infrastructure for it, and its own source names the gaps that remain.

### 4.3 Consequences for the target

- **The Noether formula** (**[literature]**; Faltings 1984, Moret-Bailly 1989). For a semistable arithmetic surface over O_K:

    12·deg f_*ω = (ω·ω) + Σ_v δ_v log Nv + Σ_σ δ(X_σ) − 4g[K:ℚ] log 2π.

  Here δ_v is the number of singular points of the geometric fibre at v of the regular semistable model; equivalently, it is the sum of the node thicknesses on the stable model. "Full thickness" therefore naturally includes δ(X_σ). Including it is not a free budget term.
- **Genus one.** For a minimal regular semistable elliptic model, ω_{X/O_K} = f*f_*ω (**[literature]**: the canonical bundle formula), so (ω·ω) = 0. The full-thickness height bound, with δ(X_σ) included, is then the Noether formula itself. The bound is true, and in genus one there is nothing new to prove. A theta or localization argument that reproduces it would still be a meaningful consistency check of the bookkeeping, including every constant, sign and torsion term. That is how gate H5 should be read.
- **An earlier framing withdrawn.** I had posed a dichotomy: "tautological if archimedean terms are allowed, Hall-strength if not". Its second half is about a version that leaves out δ(X_σ). The project never proposed that version, so it is not a criticism of the programme. I also do not claim a precise equivalence with Hall's conjecture here.
- **Genus g ≥ 2.** Write T = Σ_v δ_v log Nv + Σ_σ δ(X_σ). By the Noether formula, an inequality deg f_*ω ≤ c·T + c′ is equivalent, after changing the constants, to (ω·ω) ≤ c″·T + c‴. (**[checked]**: this is linear algebra on the formula, in both directions.) This is the BMY-type content. I am not aware of a proof in the literature, and it should be treated as open pending a literature check.

  For orientation (**[literature]**: S.-W. Zhang, Invent. Math. 2010), the admissible self-intersection ω_a² is related to the height of the Gross–Schoen cycle plus local φ-invariants.
- **The covering trick does not apply as it stands** (**[assessment]**). Parshin's covering argument deduces Mordell-type consequences from bounds that depend on the *reduced* bad support. Under the covering construction, the thickness at the primes where the rational point meets the branch locus grows with the height of that point, so feeding a full-thickness bound into the same deduction is circular. I am not aware of any reduction from the full-thickness inequality to abc or effective Mordell. The project's decision not to escalate to the reduced conductor is consistent with this.

**Corrected verdict [assessment]:** the programme's target is legitimate. Nothing shown in this discussion proves it fails.

## 5. The remaining issue: scale of the archimedean term

What survives the correction is a narrower, technical point. It rests on the branch's own computations:

- **[checked]** For the marked period lattice of E_τ with its polarization-normalized metric, the findings note computes:
  - h_θ(H₁(E_τ, ℤ); 1) = ½ log Im τ + o(1);
  - β → 0 as Im τ → ∞;
  - by contrast, δ(E_τ) grows *linearly* in Im τ (Section 4.2).
  
  The theta quantities measured so far therefore see archimedean degeneration only at logarithmic scale.
- **[checked, from the findings note's I_m computation]** At finite places the linear thickness also appears as a torsion length, length(ω/Ω¹) = m. It does not appear as the theta size of a polarized lattice.
- **[assessment]** The linear term is therefore expected to come from comparing the integral algebraic structure with the metric:
  - at ∞, the determinant/Quillen metric and analytic torsion, i.e. the route through which δ(X_σ) enters by bosonization;
  - at finite places, torsion lengths.
  
  It should not come from Gaussian sizes of polarized period lattices alone. For the localization and theta mechanism to reach the full-thickness target, it has to produce δ(X_σ) as the archimedean term of its ambient bound.

## 6. Recommendations

1. **Gate H3.** State the archimedean budget term explicitly as δ(X_σ), or in its analytic-torsion form, rather than "periods/Green/degeneration".
2. **Attach the theta construction to Quillen-metrized determinant objects.** Use the existing DRR, `WentworthConstants`, `DeligneConstant` and `QuillenHeatZeta` infrastructure, so that the archimedean contribution can be compared with δ(X_σ) at the right scale.
3. **Genus one as a bookkeeping test.** Check that the construction reproduces the Noether formula exactly in genus one, with all constants, signs and torsion terms.
4. **Formalize the graph lifting bound** β_Γ ≤ ½ log τ(Γ) on top of `Lattice/GaussianQuotient.lean`.
5. **Compute s(E_Hdg)** for an explicit semistable elliptic family, as the findings note proposes, and compare its τ_σ-dependence with δ(E_σ).
6. **Before any downstream use, verify the [literature] items against their sources:**
   - the Jorgenson/Wentworth asymptotic constants, in particular the separating-node coefficient;
   - Faltings's genus-one δ normalization;
   - the exact form of the Noether formula.
7. **Treat genus g ≥ 2 as the real content:** bounding (ω·ω) by both finite and archimedean thickness.
