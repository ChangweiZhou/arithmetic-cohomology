# Note (31 October 2026): ideas for a better arithmetic analog of Parshin's argument

**Status:** discussion and research directions. This note has no new Lean theorem and changes no Lean source. Nothing here is a theorem about the Parshin inequality.

Each claim carries one of these labels:

- **[derived]** algebra written out here from standard facts that are named.
- **[literature]** a known result quoted from memory and not re-read in this session. Check it against the source before relying on it.
- **[assessment]** an opinion or proposal.

**Context:** `NOTE_2026-10-31_AUDIT_OF_FOUNDATIONS_OPEN_BASE_AND_DE_RHAM_NOTES.md` on this branch, and the notes it audits on `codex/parshin-branch` (up to `77fed6c25`).

## 0. Starting point

In function fields, Parshin's ambient group H²_c(U) is topological. Algebraically, it is the cohomology of the Gauss–Manin connection ∇ along the base.

Every native arithmetic object built so far is coherent and has no ∇:

- vertical coefficient twists;
- the S-adic completion;
- the relative de Rham complex [O_X → ω].

Each one reproduces the height as its endpoint term. Over Spec O_K the base has no derivation, because Ω¹_{O_K/ℤ} is torsion. So we need either a substitute for ∇ or an argument that never needs one. **[assessment]**

## 1. Correction: family-specific bounds follow from classical tools

`NOTE_2026-10-30_WHAT_IS_STILL_MISSING_FOR_PARSHIN.md` §4, item 1, says I was not aware of a bound w ≤ c₁B + b·d_K + C in a declared family. For one-parameter families such a bound follows from classical tools, as follows. **[derived]** (Every ingredient is standard and labelled [literature] where quoted.)

**Setup.** Let 𝒳 → T be a non-isotrivial family of genus-g curves over a smooth projective curve T, defined over a number field, with at least one singular fibre. Then the boundary degree deg Δ_T > 0.

**Ingredients.**

1. *Faltings height as a λ-height.* The Faltings height of the fibre over x ∈ T(Q̄) equals a Weil height for λ|_T, up to O(log h). The reason is that the Hodge metric is good in Mumford's sense. **[literature]**: Faltings; Moret-Bailly.
2. *Finite part of B.* At a finite place v, the thickness of a node of the stable model of the fibre equals the local intersection multiplicity (x·Δ)_v. Locally, a node deforms as xy = t, and Δ = {t = 0}. **[literature]**
3. *Archimedean part of B.* Near each cusp of T, de Jong's one-parameter asymptotics give
   δ_F(X_t) = −(ℓ(Γ) + ε(Γ))·log|t| − 6·log det Im Ω(t) + O(1).
   Since ℓ + ε > 0, this gives δ_F ≥ c_T·g_Δ − C_T, where g_Δ is a Green function for Δ|_T. **[literature]**: de Jong, arXiv:1511.06567. The one-parameter scope is enough here.
4. *Height comparison on a curve.* For line bundles L, M on T with deg M > 0 and any ε > 0, (deg L/deg M + ε)·M − L has positive degree, so it is ample. Therefore h_L ≤ (deg L/deg M + ε)·h_M + C_ε.

**Conclusion.** Combining these gives h_λ ≤ c′_T·B + C′_T on T(Q̄). Noether's formula 12h_λ = w + B − 4g log 2π then gives w ≤ (12c′_T − 1)·B + C″_T.

**Consequences [assessment]:**

- The result agrees with the project's Picard-family computation, W − 3(D + δ_F) = O(1).
- Gate H5 of `THETA_HODGE_LOCALIZATION_RESEARCH_NOTE_2026-10-29.md` asks for "one nontrivial uniform family". That gate does not test the arithmetic method.
- The real content is **uniformity over all of moduli**. In function fields this uniformity comes from Griffiths curvature, which applies to every base curve.
- The argument above is the baseline that any new method should beat on uniformity.

## 2. The Vojta dictionary: full thickness is the untruncated regime

The dictionary itself is **[literature]** (Vojta, LNM 1239, 1987). The application to this project is **[assessment]**.

- **Thickness as a counting function.** Full thickness Σ_v m_v·log Nv is Vojta's counting function N_Δ, counted with multiplicity. The archimedean term δ_F behaves like the proximity function m_{Δ,∞} to the boundary.
- **B as a boundary height.** So B is expected to be comparable to the height h_Δ on M̄_g. Uniformity of this comparison is not established: the remainders in item 3 of §1 are one-parameter only.
- **Truncated versus untruncated.** Reduced support, i.e. the conductor, is the *truncated* counting function. Truncated inequalities are of abc strength. Untruncated inequalities are of Roth / Schmidt / Vojta–Faltings type.
- **Which methods prove which.** In function fields, truncated results are proved with derivatives: Mason–Stothers via Wronskians, Arakelov's inequality via Kodaira–Spencer. Over number fields there is no such derivative. The known substitute is Diophantine approximation, and it proves *untruncated* inequalities:
  - auxiliary sections from Siegel's lemma;
  - index or zero estimates: Roth's lemma, Dyson's lemma, Faltings's product theorem.
- **Heuristic link to the target.** Write Vojta's main conjecture, without truncation, for the pair (M̄_g, Δ): h_K(x) + m_Δ(x) ≤ d(x) + ε·h_A(x) + C outside an exceptional set. With K_{M̄_g} = 13λ − 2δ₀ − 3δ₁ − 2δ₂ − ⋯ (Harris–Mumford, **[literature]**, recalled, with the usual stack/coarse caveats), this gives roughly
  h_λ ≤ (3/13)·h_Δ + d/13 + ε·h + C.
  That is the shape of the project target h_λ ≤ B/3 + ⋯, with a smaller coefficient. This is a heuristic, not an implication I have checked in detail.

**Conclusion [assessment].** Choosing full thickness places the target inside a deep open conjecture. It is, however, in the regime where derivative-free methods exist.

### Proposed template (Thue–Siegel–Roth–Vojta) [assessment]

1. **Construct auxiliary sections** on a suitable product, such as X^n, a Jacobian, or a level cover of M̄_g. Require high vanishing along the boundary or the diagonal.
2. **Prove they exist with small norm.** The project's theta toolkit — h⁰_θ, arithmetic Riemann–Roch, positivity — is exactly a Siegel-lemma engine for this step.
3. **Bound the vanishing from above** by an index or zero estimate, and compare with the Liouville-type lower bound given by the product formula.

**Risk.** Subspace-theorem methods for integral points (Corvaja–Zannier, Levin; **[literature]**) need *many* ample boundary components. M̄₃ has only δ₀ and δ₁, and these are not ample. Level covers split δ₀ into many components, but they are still not ample. No way around this is known to me. This is a research direction, not a plan.

## 3. Faltings's isogeny argument: étale data controlling heights

This revises the assessment of p-adic Hodge theory in `DISCUSSION_RECORD_2026-10-30_REVIEW_OF_THETA_HODGE_AND_ADELIC_NOTES.md` §3, which kept it off the critical path. **[assessment]**

The one known mechanism in which local-system data, the Tate module, controls Faltings heights is Faltings's isogeny argument (1983). It rests on Raynaud's formula **[literature]**, recalled (Raynaud, *Hauteurs et isogénies*):

  h(A/G) = h(A) + ½·log #G − d⁻¹·log #(e*Ω¹_{G/O_K}).

Here G ⊂ A is a finite flat subgroup scheme over O_K. The cotangent term is computed with p-adic Hodge theory: Hodge–Tate weights, Raynaud's results on finite flat group schemes.

- **What this shows.** It is a genuine bridge from ranks to sizes, so p-adic Hodge theory has a real role.
- **Its limitation.** It controls height *differences* along isogenies, not absolute heights.
- **What it suggests.** The isogeny (Hecke) direction acts as a discrete substitute for a base direction.

### A link to the graph theorem

For a split semistable fibre, the component group Φ_v of the Néron model of the Jacobian has order equal to the number of spanning trees of the dual graph of the regular model. **[literature]**: Raynaud; it is the Jacobian of the graph.

In unit edge lengths, the bound from `ADELIC_PARSHIN_CONSTRUCTION_AND_SKELETAL_BOUND_2026-10-29.md` §7 therefore reads **[derived]**

  β_Γ ≤ ½·log #Φ_v.

**Suggestion [assessment].** Place the graph and finite block in the Néron-model sequence 0 → J⁰ → J → ⊕_v i_*Φ_v → 0. This is a genuine localization sequence for a group-scheme "local system", and Raynaud-type formulas give exact degree changes in it.

## 4. Tests to apply before building

1. **Function-field screen.** If a candidate's analog is coherent cohomology of the de Rham bundle ℋ, or coherent compact support on U, expect the height to reappear as the endpoint. If it is ∇-cohomology, or another operation that bounds flat sections by rank, the candidate is worth building. (See the 31 October foundations audit, §3.)
2. **Kodaira-fibration test [derived].** Kodaira fibrations have δ = 0 but K²_{V/B} > 0. Only the base term (2g−2)(2b−2) saves the inequality. The arithmetic analog is curves with everywhere good reduction and bounded δ_F. A method that produces only boundary terms, and never the field term d_K, cannot be right.
3. **Vojta screen.** Any step whose analog is truncated (reduced support) is of abc strength. Keep full multiplicity throughout.
4. **Baseline.** Write out the classical argument of §1 for one declared genus-three family. A new method counts only if it improves uniformity over that baseline.
5. **Genus-one calibration.** Any proposed bound must be compatible with Noether's formula in genus one (31 October Price/vertical-localization audit, §5).

## 5. Ranking [assessment]

1. **§2 is the most promising conceptually.** It matches the project's full-thickness design, and the existing theta machinery is the right engine for its Siegel-lemma step.
2. **§3 is the most concrete short-term link.** Néron models and isogenies give a localization setting with exact formulas.
3. **§1 should be done first.** It is cheap, and it sets the bar that any arithmetic Hodge-localization method has to beat.
