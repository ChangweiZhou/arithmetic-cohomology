# Critic review of `docs/Jorgenson/ROADMAP.md` (2026-10-30)

Reviewed: `jorgenson/branch` @ `3b377983d` (`/home/user/jorgenson`).

Sources checked independently:
- the paper PDF, pp. 1–31 (§§0–4 in full);
- Deligne §11 (`docs/references/deligne_determinant_cohomology_en.tex:3693–3790`);
- the Lean source.

Only one scratch Lean file was compiled: `/tmp/claude-0/-home-user-arithmetic-cohomology/c0b96df7-e26c-57dc-b2d6-64f01e40328d/scratchpad/VacuityCheck.lean`, with `lake env lean`. It produced lint warnings only. No repo file was edited.

## Verdict

The roadmap's inventory of the Lean source is accurate (§2 below). Its plan has five problems.

1. **The milestone it targets is vacuous.** The end goal, "an inhabitant of `OneNodeDegeneration` for each g ≥ 2", can be met today with constant data (B1).
2. **It takes the most expensive G8 option.**
   - The paper's Thm 3.13 is about the analytic quantity of Thm 1.2 ("a(g), *as realized in Theorem 1.2*", p. 21). Call it J.
   - Restating the genus law for J moves items 4 and 5 (two XL items) off the critical path of Thm 3.13 (B2).
3. **The g = 2 repair does not close as written.**
   - It also hides a dependency that makes it L-sized, not S/M.
   - It contradicts G10's "one concrete base per genus" scope (B3).
4. **It misses or misstates several steps on the analytic side.**
   - The `theorem_3_12` endpoint shape is wrong.
   - The paper has an unproved r-independence step for S.
   - The small-eigenvalue issue is misread.
   - AtlasPort is compact-only.
   - ha1 must hold on genus-1 plumbing fibres (M1–M4).
5. **It puts research-scale items on the ★ path.** Deligne 11.3, and Lundelius–JoLu1–JoLu2 inside item 14, are cited inputs in the paper. They should stay cited (M5).

A cheaper, honest milestone exists: Thm 3.13 for concrete J, with exactly the paper's cited inputs stated as Props about concrete compact objects. It is a few weeks of work, and it de-risks normalization and statement shapes before any D4/D5 effort (§5).

---

## 1. Prioritized issues

### Blockers

#### B1. `OneNodeDegeneration` (and `MumfordNormData`) are vacuous; "inhabit it" is not a meaningful milestone

**Evidence**
- `ForwardJorgensonGenusLaw.lean:67–109`: every field is a free real, function or filter. Nothing ties `logDetS₁`, `c₁`, `theta₁`, `x₁`, `ℓ`, … to a surface.
- The scratch file builds an inhabitant from constants, given only the identity `A g₁ − A g₀ = A (g₁−1) − A (g₀−1)`. Two declarations show this:
  - `trivialDeg` constructs the inhabitant;
  - `hdeg_of_affine` proves `hdeg` for every affine `A`.
  It compiles against the built olean.
- So `hdeg` is equivalent to the recursion (3.6). `theorem_3_13` carries no information until each field is definitionally a concrete quantity.
- The same holds for `Theorem12.MumfordNormData g a` (`ForwardJorgensonTheorem12.lean:42–70`): it is inhabitable for every `a`.

**Risk.** Roadmap item 17 ("`OneNodeDegeneration` inhabitant for each g ≥ 2") can be "completed" in a way that proves nothing. Under deadline pressure, a subagent could also partially fill fields with locally convenient terms.

**Recommended change**
- Redefine D6's acceptance criterion as follows.
  - Add a structure `GeometricOneNodePair` whose fields are only geometric data:
    - bases, marked points and coordinates;
    - base metrics;
    - spin atlas and marking;
    - a common τ-sequence.
  - Add a function `toOneNodeDegeneration`. Each analytic field of its output must be `rfl`-equal to a named concrete definition. The audit checks the `rfl` lemmas.
- State the anti-vacuity rule in ROADMAP §6.

#### B2. G8: restate Thm 3.13 for the analytic invariant J; do not port Φ

**Evidence**
- Paper p. 21: "Deligne's constant a(g), *as realized in Theorem 1.2*". The proof only ever manipulates the right side of Thm 1.2:
  `J(X) := 4[log det Δ_S + ½ c_Δ(X) − log‖θ‖²(0,Ω)]`.
- Deligne's a enters only through Thm 1.2 and its constancy in g.
- Porting Φ to `LineAtlas` (roadmap item 1, option (a)) means building analytic Deligne pairings ⟨L,M⟩, the RR isomorphism and the Mumford isomorphism on non-algebraic surfaces. This duplicates the Mumford branch in a setting where it does not exist.
- Today's `ActualLineData.phi` is not normalized even on X_σ:
  - `DeligneRHSPairings` has free `omegaLog` and `pairLog`, constrained only by anomaly laws (`ForwardDeligneMetricIndependence.lean:199–213`);
  - `delignePhi` uses an arbitrary generator `t` (`:301–306`, `:378–389`).
  So `deligne_11_2_actual` determines `a` only up to an arbitrary constant. Φ is far from usable anywhere.

**Recommended change**
- Make item 1's decision: **genus law for J : Surface → ℝ on `FiniteHolAtlas`/`LineAtlas` surfaces.**
- Cited inputs:
  - (C1) J depends only on g for g ≥ 3. This follows from Deligne 11.3/11.4, Thm 1.2 and Riemann existence (every compact Riemann surface is algebraic). It is honest because the paper cites exactly these.
  - (C1′) J = 0 in genus 1. See M1.
- The bridge "Deligne's a(X_σ) = J(X_σ)" (`MumfordNormData` with actual quantities on X_σ) becomes a separate track. That track ends at `theorem_11_4_constant`. Items 4, 5, 6 and 19 move there and leave the ★ path.
- Effects:
  - item 18 (ha1) no longer depends on item 4 (Faltings);
  - G8 shrinks from "XL in every option" to roughly M (define J on fibres; Polyakov; P¹ and torus identifications).

#### B3. The g = 2 repair (headline 3, G9, item 2) does not close as written, and its cost is hidden

**Evidence: an abstract model of the relations.**

Setup:
- J is constant for g ≥ 3, J ≡ 0 on genus 1, and J(P¹) = a₀.
- A same-rate pair (family F₁ of genus g₁ → base B₁; family F₀ of genus g₀ → base B₀) gives
  `lim[J(F₁(ℓ)) − J(F₀(ℓ))] = J(B₁) − J(B₀)`.

The roadmap's lemma uses two kinds of pair:
- (2,1), with a fixed genus-2 family F: lim_F J = −a₀.
- (3,2), with an arbitrary genus-2 base X′ and the same F: J(X′) = J(3) + a₀.

This is "independent of X′", as claimed. The (4,3) pair then gives J(4) = J(3) − a₀, and the higher pairs give J(g) = J(3) − (g−3)a₀.

**Nothing fixes J(3).** For every c, the assignment
- J(g) = (1−g)a₀ + c for g ≥ 3,
- J(any admissible genus-2 base) = −a₀ + c,
- lim_F J = −a₀,

satisfies every one-node relation, including (3,1), (g,1) and (2,2).

The recursion closes (c = 0) only if some admissible genus-2 base is also a member, or a limit of members, of a genus-2 family. For example: the fibres F(ℓ) are themselves admissible bases for genus-3 plumbing. The roadmap's sentence "independent of X₁′, hence a is constant on genus 2" silently assumes exactly this.

**Hidden cost**
- "Admissible base" means all the base data is available for that surface:
  - G10 data (`NormalizedSeedCollection`, `FixedBPeriodData`, hpos, htheta);
  - spin and characteristic (G7);
  - metric flat in the marked disks.
- So the repair needs G10 **for plumbing fibres** (iterated plumbing) or for all genus-2 surfaces.
- G10 and item 11 are scoped as "one concrete base curve of each genus", which is inconsistent with this.
- Item 2 is therefore L or more, not S/M, and it depends on 10 and 11.

**Options (choose explicitly)**
- **(R-a) Iterated plumbing.** Produce G10 data on `Fiber B τ` itself, using D1b's normalized forms plus third-kind seeds at two new points. This closes c = 0, and it is also the natural G10 strategy (M6).
- **(R-b) Two-node route for g ≥ 3.**
  - A (5,3) pair with two nodes each gives J(5) − J(3) = J(3) − J(1). That pins c = 0 without touching genus 2.
  - Check: J(5) = J(3) − 2a₀ from the (g,1) one-node pairs, so J(3) = −2a₀.
  - The paper's Thm 2.4 is already multi-node.
  - Cost: two-node D1/D1b/G5. D4 and D5 are local per collar.
  - Genus 2 itself still needs (R-a) for every genus-2 curve.
- **(R-c) Carry "J constant in genus 2" as an explicit, flagged hypothesis** in the first milestone. Deligne 11.3 does *not* cover it; the printed proof has the gap.

**Recommendation.** Take R-c for milestone M0 and R-a as a follow-up. Re-size item 2 to L, with dependencies on 10 and 11 (in their fibre-level form).

### Major

#### M1. ha1 is needed on genus-1 *plumbing fibres*, not only on ℂ/Λ

**Evidence**
- In the g = 2 step, the g₀ = 1 family consists of plumbed P¹'s. So `thm12_family₀` needs J = A 1 = 0 on those fibres for all small τ.
- Every recursion that reaches a₀ goes through such a family.
- `theorem_8_2` (`ForwardJorgensonGenusOne.lean:102`) is about `jorgensonGenusOneA a b hb c`, a concrete flat-torus expression. Its spin kind `c` is free: all three even kinds give 0.

**Recommended change**
- Item 18 should become "J = 0 on the genus-1 fibres of the g₀ = 1 family".
- The cheapest route is the Tate presentation:
  - P¹ plumbed at 0 and ∞ is ℂ*/τ^ℤ ≅ ℂ/(ℤ + τ′ℤ) with τ′ = log τ/2πi (see `docs/Jorgenson/FORWARD_TATE_ONE_NODE_20261011.md`);
  - a biholomorphism of `LineAtlas` surfaces plus invariance of J under it;
  - Polyakov (scalar and spin) from the grafted metric to the flat one;
  - the factor-4 ledger;
  - characteristic matching: zero characteristic ↔ `.diagonal`.
- Size M–L. Alternatively, cite it in M0 as C1′.
- Remove the "which spin kind is S" sub-item: Thm 8.2 covers all three even kinds. What is needed is char↔kind matching.

#### M2. `theorem_3_12`'s documented endpoint is false as stated; the paper has an unproved r-independence step for S

**Evidence**
- `ForwardJorgensonZetaContinuity.lean:137–145` says the relative S-trace "converges pointwise … to the difference of the compact S-heat traces of the normalizations".
- That is not what happens. By Thm 4.1 (p. 25), the ℓ → 0 limit is the **cusped** limit surface with metric μ.
- The compact metric μ′ enters only through Thm 4.2 (p. 27). Thm 4.2 is an r → 0 limit of a *different* family μ^{(r)}.
- Heat traces of the cusped pair and the compact pair differ pointwise in t. Only the determinants agree. So `hF` with compact F₁, F₀ is unsatisfiable in general.
- The paper (p. 31) joins the two limits without proof. That needs relative S-det(cusp, μ) = relative S-det(cusp, μ^{(r)}) for all r. This is the analogue of Prop 3.10's "for every r" (p. 20) for S, and it is never stated for S.

**Recommended change**
- Feed `theorem_3_12` (or `derivValue_tendsto`) the cusped S-traces.
- Add an item: **determinant-level cusp erasing for S**, i.e. Thm 4.2 plus r-independence.
  - Sketch of r-independence: on compact X_ℓ, modify both families identically inside the isometric collars. Compact Polyakov (j = ½ and the J-combination are local) shows that the difference of the two `logDetS` values does not depend on the collar profile. Then let ℓ → 0 for each profile.
  - Size M once Thm 4.2 exists.
- Fix the docstring now (size S), so nobody tries to prove `hF` against the compact traces.
- Possible simplification to check early. With the NS twist, half-integer angular modes give the S-Laplacian on a hyperbolic cusp a confining potential ~4π²n²y². Then:
  - the spectrum would be discrete;
  - the alternating periodization makes K_S(z,z,t) decay super-exponentially up the cusp;
  - individual cusped S-traces would be finite;
  - Def 4.4's relative trace for S would be unnecessary;
  - `theorem_3_12`'s F₁ − F₀ shape would work with cusped F_i.
- Verify this (1-day math spike) before designing D5 for S.

#### M3. G1 misreads the paper on small eigenvalues; the printed Thm 3.11 has a misprint relevant to the statement shape

**Evidence**
- p. 22 says only that "there are no small eigenvalues of Δ_O *approaching zero*". It does not say there are none.
- Small eigenvalues in (0, ¼) of grafted families generally exist; for example, scale the base metric up. So the roadmap's option "prove there are none for irreducible nonseparating limits" is not available.
- The paper never derives the convergence lim(c₁ − c₀) = c′₁ − c′₀ that it needs. It requires sev(X_ℓ) → sev(cusped limit), including the case of eigenvalues tending to ¼ from below.
- Thm 3.11's displays (p. 21) contain misprints:
  - the second display swaps indices;
  - the right side uses sev on the *compact* X′, where it should be the cusped limit.
  None of these is in PAPER_STATUS.

**Recommended change**
- Since O-relative theory is a cited input of the paper (Lundelius, JoLu1, JoLu2), cite Thm 3.11 in the **compact-endpoint form actually used**: `c(X_{ℓ,1}) − c(X_{ℓ,0}) → c(X′₁, μ′₁) − c(X′₀, μ′₀)` for same-rate grafted pairs with irreducible one-node limits.
- Every object in this form is compact and already defined (`plumbingZetaDeterminant`, `AtlasPlumbing.lean:92`).
- Drop the sev glue from item 15. Record the misprints.

#### M4. Item 14 (D5) is several research papers plus a missing noncompact spectral stack; split it and cite the O part

**Evidence**
- Item 14 bundles Defs 3.1–3.3, Props 3.4, 3.5, 3.8 and 3.10 (the Lundelius thesis, JoLu1 and JoLu2: continuous spectrum and relative traces on cusps) with S-cusp theory and sev, all as one "XL".
- The whole AtlasPort stack is **compact-only**: `[CompactSpace 𝔐]` at `Surface/AtlasPort/IntegratedZetaDeterminant.lean:21` and `IntegratedWeakResolvent.lean:28`.
- `Degeneration/` has cusp *geometry* only. Nothing on the branch can host an operator on a cusped surface yet. The roadmap does not mention this.

**Recommended change**
- Split item 14:
  - **14a (S only, Jorgenson's own §4):**
    - a minimal noncompact S-operator on the cusped limit (possibly discrete; see M2);
    - Thm 4.5, Thm 4.2 and r-independence.
  - **14b (O):** cited permanently (M3).
- Add the noncompact operator infrastructure as an explicit item.

#### M5. Item 3 (Deligne 11.3, XL, "not started") must not sit on the ★ path

**Evidence**
- 11.3 needs H¹(𝓜_g, ℝ) = 0 and a normal compactification with boundary of codimension ≥ 2 (Deligne tex `:3753–3762`). Neither is remotely available in Mathlib.
- The paper cites Deligne for it.

**Recommended change.** Decide now that 11.3 is permanently cited. State it as C1 in J-form, including Riemann existence.

#### M6. G10 (item 11) is mis-scoped and mis-sized

**Evidence**
- "One concrete base curve of each genus h ≥ 0" means infinitely many genera. That requires a uniform explicit family with:
  - Riemann bilinear relations;
  - θ(0, Ω₀) ≠ 0 for a chosen marking (Thomae-type control; even theta-nulls of hyperelliptic curves vanish for g ≥ 3).
- That is not "L".
- It also does not serve B3, which needs fibres as bases.
- `NormalizedSeedCollection` leaves ι an arbitrary `Fintype` with no link to the genus (`FayNormalizedSeedCollection.lean:27–37`). So without D1b's marking, even the data's meaning is unchecked.

**Recommended change.** Build bases by **induction through iterated plumbing**, starting from P¹ (whose third-kind form is explicit):
- Im Ω > 0 for small τ follows from the Cor 2.3 block asymptotics.
- θ ≠ 0 for small τ follows from the Thm 2.4 limit.
- Normalized forms on the fibre come from D1b's sewing.

This is the same requirement as R-a in B3. The alternative is general Hodge theory on `FiniteHolAtlas`. Either way, size L–XL. Re-plan 10, 11 and 2 together.

#### M7. Missing items (needed for Thm 3.13, absent from §6)

| Missing item | Notes | Size |
|---|---|---|
| **Spin (j = ½) Polyakov on `LineAtlas`/plumbing fibres** | Needed for metric-independence of J: ha1 with μ′ versus flat, a(0) with μ′ versus round, and the r-independence in M2. Noted as S in the §1 table, but not in §6. | S/M |
| **A genus function on fibres** | Needed to state C1. For example, the finrank of holomorphic differentials, using `SurfaceNormalizedBasisCompleteness`. | S/M |
| **h⁰(S) = 0 analytically** | On bases (θ ≠ 0 ⇒ ker Δ_S = 0 is Riemann vanishing: cite, or prove on concrete bases) and along the family. Needed for `UniformControl.large` and for J being defined. | M |
| **P¹: AtlasPort J = `deligneA0Jorgenson`** | Listed only inside item 9. Make it its own test. | M |
| **Same metric for both determinants** | `plumbingArea` and `plumbingSpinAtlasMetric` must be built from the same `A`, and the spin metric must be ρ^{1/2} of it. | S |
| **Anti-vacuity `GeometricOneNodePair`** | See B1. | S |

#### M8. G6 is real, but the roadmap's "about ¼" must be exact and checked first

**Evidence: the factor is exactly 4.**
- `ModelHeat/McKean.lean:14`: "Wentworth operator ∂̄*∂̄ equals ¼(−Δ)".
- Codex already defines `plumbingSpinFormLaplacian := (4 : ℂ) • Δ` (`Degeneration/PlumbingSpinFormLaplacian.lean:34–36`).
- The paper: Δ_O = d*d and Δ_S = 2Δ_∂̄ = D² (p. 7; P¹ eigenvalues (k+1)²).

**The shift.** Using AtlasPort determinants naively, `log det(cΔ) = log det Δ + ζ(0) log c`, together with ζ_S(0) = (g−1)/6 and ζ_O(0) = (1−g)/3 − 1, gives J_naive = J_paper + 4 log 2 for all g.
- A g-independent shift is invisible to `adjacent_difference`.
- But J_naive(1) = 4 log 2 ≠ 0. So the conclusion becomes J(g) − 4 log 2 = (1−g)(J(0) − 4 log 2), which is wrong.
- The volume convention has the same effect: −½ log v in J/4.
- A g-linear error, such as (det 2 Im Ω)^{1/2}, is also caught only by ha1.

**Recommended change**
- Define `paperJ` once in Lean, with the explicit `4 •` (equivalently, the `4^{ζ(0)}` correction).
- Make two numeric tests the very first work, before any D4 effort:
  - "`paperJ` on a flat-torus `LineAtlas` = `jorgensonGenusOneA`";
  - "`paperJ` on P¹ = Def 1.3".
- The Quillen-norm (det′^{−1/2}) and Lang/Arakelov conventions matter only for the X_σ bridge track, not for the genus law of J. Say so.

### Minor

- **m1. "Two spin Laplacians" (G4, item 8, size M) is moot.**
  - `plumbingSpinResolvent := complexFibreIntegratedWeakResolvent L Q G H` (`PlumbingSpinResolvent.lean:27–30`).
  - The AtlasPort ζ-determinant's eigenvalues are built from that same resolvent (`AtlasPort/IntegratedResolventHilbertBasis.lean:30,73`).
  - The only relation needed is `det(4Δ) = 4^{ζ(0)} det Δ`, which is S.
  - The real comparison is compact operator versus Codex's *cylinder model* operator. That belongs to D4 (the cutoff-transfer files) and uses `4 • Δ`.
  - Re-scope item 8 accordingly.
- **m2. `theorem_11_4_constant` does not take the normalization lemma.** It is `theorem_3_13` restated (`ForwardDeligneTheorem11.lean:91–96`). The §2.1 line "plus the normalization lemma" is inaccurate.
- **m3. Same-rate pairs.**
  - Abstract `lemma36₀` holds even with different N₀, since the ratio of log-logs tends to 1. Isometric collars, which the analytic fields need, require τ₁ = τ₀ and equal neck weights (G5 is right).
  - For B3/R-a, limits taken along different pairings are along tails of 1/n, so they agree. Note this explicitly.
- **m4. Misprints to add to PAPER_STATUS.**
  - Thm 3.11: index swaps, and sev on X′ (M3).
  - Thm 4.5(c): λ uses X₀ twice.
  - p. 31: "unlike … S (see Prop 3.8)" should read O.
  - Prop 3.5: "log vol = vol₁ − vol₀".
  - Def 1.3: "a(g)/4" should read a(0)/4.
- **m5. §5 nuance.** Neither result is the paper's "only one point away from the cusp" statement:
  - `conjKernel_sub_le` needs both |z|, |w| ≤ R (`ConjugateFamily.lean:413–416`);
  - (4.13) is only on `collarBox` with t ≥ t₀ > 0 (`CollarLimit.lean:249–255`).

  Also, ModelHeat's `heatKernel` is not yet proved to solve the heat equation (`McKean.lean:35`). If O is cited (M3), scalar ModelHeat leaves the ★ path; deprioritize the scalar K_h heat equation in item 19.
- **m6. The "intermediate target" is not intermediate.** It equals full analytic completion, including JoLu for O. Its listed path also omits items 9 and 10, which are needed for ha1 and the characteristic. Replace it with M0 (§5).
- **m7. Stale text.** Headline 5 and item 0 are resolved, so delete them. The Owner column still says "Codex"; replace it.
- **m8. Missing ownership/track labels.** Items 6, 19 and 20 are Deligne-11.4-bridge or §7 work, not Thm 3.13. Label the tracks.
- **m9. Process risk.** About 500 `Degeneration/` files so far yield model-cylinder operator theory only. At that granularity, D4 and D5 will balloon. Build the conditional skeleton top-down first (M0), with every remaining gap a named Prop about concrete objects. Then fill the gaps against fixed target shapes.

---

## 2. Spot-check of factual claims (Lean)

| # | Roadmap claim | Verdict | Evidence |
|---|---|---|---|
| 1 | `theorem_3_13 (A : ℕ → ℝ) (hdeg …) (ha1 : A 1 = 0) : ∀ g, A g = (1−g)·A 0` at `:164` | Confirmed | `ForwardJorgensonGenusLaw.lean:164–167` |
| 2 | `OneNodeDegeneration` fields as listed; sign convention matches `MumfordNormData.theorem_1_2` | Confirmed (but vacuous: B1) | `:67–109`; `ForwardJorgensonTheorem12.lean:95–98`; scratch `VacuityCheck.lean` |
| 3 | `MumfordNormData` fields `eq_1_7`, `eq_1_8`, `eq_1_9`, `eq_1_10`, `eq_1_12`, `deligne` | Confirmed | `ForwardJorgensonTheorem12.lean:42–70` |
| 4 | `theorem_3_11` hypotheses `prop38`, `polyakov`, `polyakov_lim`, `prop310`; conclusion with `sev` | Confirmed | `ForwardJorgensonZetaContinuity.lean:168–175` |
| 5 | `theorem_3_12` takes `UniformControl`, `h₁ h₀`, `hF`, `hb`, `hc` | Confirmed; its docstring endpoint is wrong (M2) | `:146–151`, `:137–145` |
| 6 | `UniformControl` fields (`small` on (0,1], `large` on (1,∞)) | Confirmed | `:64–72` |
| 7 | Nothing inhabits `OneNodeDegeneration`, `MumfordNormData` or `UniformControl` | Confirmed: only the defining files, `ForwardDeligneTheorem11.lean` and two `Verification/*Audit.lean` | grep |
| 8 | `ha1` is not discharged by `theorem_8_2` | Confirmed: `theorem_8_2` is about the concrete `jorgensonGenusOneA`, for any of three kinds | `ForwardJorgensonGenusOne.lean:60–64,102–104` |
| 9 | `tendstoUniformlyOn_conjKernel` = scalar (4.13) on compact boxes, t ≥ t₀ > 0 | Confirmed | `ModelHeat/CollarLimit.lean:249–255` |
| 10 | `conjKernel_sub_le` is near-diagonal (|z−w| ≤ ¼), not (4.14) | Confirmed (also needs both points bounded) | `ModelHeat/ConjugateFamily.lean:411–416`; docstring mislabels it "(4.14)" at `:26`, `:411` |
| 11 | `omegaAdjDerivativeFrameAtlas` exists and is consumed only by `OriginalIsoFrameData` | Confirmed | `OmegaAdjKaehler/DerivativeAtlas.lean:16`; grep finds only `OriginalIsoFrameData.lean` |
| 12 | "Two spin Laplacians may exist" | **Refuted/moot**: same resolvent; only the explicit `4 •` differs | `PlumbingSpinResolvent.lean:27–30`; `PlumbingSpinFormLaplacian.lean:34–36` |
| 13 | No zeta or `ZetaDeterminant` in `Degeneration/` | Confirmed | grep is empty |
| 14 | `actual_theta_norm_limit` has exactly the shape of `thm24` | Confirmed (θ = −log `thetaNormSq`, x = 2π/(−log‖τ‖²)) | `FayActualOneNodePeriods.lean:63–70`; `thetaNormSq` = √det Im Ω·|θ|² at `ForwardRiemannThetaDegeneration.lean:100` |
| 15 | `graftedCoreLength_lemma_3_6` has the shape of `lemma36` for its own family | Confirmed | `Degeneration/PlumbingCoreGeodesic.lean:145–153` |
| 16 | `oneNodePeriods : Theta.OneNodePeriods ι`, sequence only (α = ℕ) | Confirmed | `FayActualOneNodePeriods.lean:35–47` |
| 17 | `plumbingZetaDeterminant` (scalar) and `plumbingSpinLineAtlas` exist | Confirmed | `Surface/AtlasPlumbing.lean:92`; `Degeneration/PlumbingSpinAnalyticData.lean:21` |
| 18 | `twoTermZetaDerivativeValue_eq_derivValue` in `AtlasPort/ForwardJorgensonPolyakovSurface.lean` | Confirmed | `:95` (an X_σ copy also exists at `Jorgenson/ForwardJorgensonPolyakovSurface.lean:95`) |
| 19 | `ActualLineData.phi` is "the closest object to Φ" | Confirmed, but it is **unnormalized**: free `t` and free `pairLog`/`omegaLog` (B2) | `ForwardDeligneMetricIndependence.lean:199–213,301–306,378–389` |
| 20 | `deligne_a_eq_neg_jorgenson` has free reals as hypotheses | Confirmed | `ForwardDeligneTheorem11.lean:82–86` |
| 21 | `theorem_11_4_constant` = "same hypotheses as 3.13 plus the normalization lemma" | **Refuted** (no normalization lemma; m2) | `:91–96` |
| 22 | Codex's `spinPeriodization` takes a supplied h-kernel | Confirmed | `Degeneration/HyperbolicSpinPeriodization.lean:3–7` |
| 23 | "Wentworth ∂̄*∂̄ ≈ ¼ d*d" | Confirmed exact ¼ ("about" should go) | `ModelHeat/McKean.lean:14` |

---

## 3. Mathematical dependency check (paper versus roadmap)

| Item | Needed for Thm 3.13? | Comment |
|---|---|---|
| Constancy of a(X) / 11.3 | **Yes** | Without it, the argument only constrains boundary limits. Cite (M5). |
| g = 2 hole | **Real** | Deligne 11.4 excludes g = 1, 2 (`tex:3773`). The repair needs B3. |
| Thm 1.2 on fibres | Only to define a(g) via J | J-route (B2) moves it into the cited constancy input C1. |
| Cusp erasing (Prop 3.10, Thm 4.2) | **Yes**, for both O and S | Collars always become cusps. For S, add r-independence (M2). |
| Small eigenvalues | O only | Needs sev continuity, not absence (M3). For S, h⁰ = 0 and λ₁ uniform (Thm 4.3). |
| Prop 7.1 / §7 | No | The roadmap is right to keep it off ★. |
| Lemma 3.6, Thm 2.4 | Yes | Both are essentially done for grafted metrics and D1b. |
| Riemann vanishing (h⁰ = 0 ⟺ θ ≠ 0) | Yes, implicitly | Missing from the roadmap (M7). |
| Spin Polyakov | Yes | Missing from §6 (M7). |

---

## 4. Answers to the specific architecture questions

1. **G8 choice.**
   - (a), porting Φ, is a dead end in effort terms: analytic Deligne pairings and RR iso on non-algebraic surfaces.
   - (b), GAGA from scratch, is XL.
   - Use **(c′): genus law for J**, with constancy cited, and Thm 1.2 applied only on X_σ for the separate 11.4 bridge. This minimizes total work. The abstract curve-dependent genus law is pure algebra (S).
2. **Statement shapes that are vacuous or unsatisfiable.**
   - `OneNodeDegeneration` and `MumfordNormData`: vacuous (B1).
   - `A : ℕ → ℝ` instantiated with Deligne's a is not honestly instantiable at g = 2 (B3).
   - `theorem_3_12`'s documented `hF` is unsatisfiable (M2).
   - `deligne_11_2_actual` determines `a` only up to a free constant (B2).
3. **Normalization traps** (all g-independent shifts, so they are caught only by ha1 and a(0)):
   - the factor 4 for the operators;
   - vol = Riemannian area of μ, where μ = ρ^{−1}(i/2π)dz∧dz̄ is the area form;
   - √det Im Ω, which is already right in `thetaNormSq`.

   Not traps for the J genus law: the Quillen-norm and Lang-versus-Arakelov conventions, and the Thm 2.4 ½ log 2 (it cancels). Make the M8 tests first.

---

## 5. Recommended revised critical path

**Phase 0 (≈1 week; S/M items; de-risks everything):**
1. Item 1 decided as the J-route. Write `ForwardJorgensonGenusLawCurves.lean`: the abstract genus law for `J : Surf → ℝ` with genus, C1, C1′, J(P¹), an explicit genus-2 hypothesis, and the pair relations. (S)
2. Define `paperJ` with the explicit `4 •` (G3: `plumbingSpinZetaDeterminant` is a one-line definition). Add `GeometricOneNodePair` plus `toOneNodeDegeneration` with `rfl` fields (B1). (S/M)
3. The normalization tests: `paperJ`(flat torus) = `jorgensonGenusOneA`, and `paperJ`(P¹) = Def 1.3 (M8). (M)
4. Fix `theorem_3_12` to the cusped endpoint. State the cusp-erasing and r-independence Props (M2). State C3 (Thm 3.11 compact-endpoint form) and C4 (Thm 3.12 compact-endpoint form) as Props about concrete objects. (S)
5. Write the spin-Polyakov target and the genus definition (M7).

**Milestone M0: honest conditional Thm 3.13 for J (≈2–4 weeks after Phase 0)**

Cited inputs:
- C1: 11.3 + Thm 1.2 + Riemann existence, for g ≥ 3;
- C1′: genus-1 vanishing, unless M1 is done;
- C2: genus-2 constancy, flagged;
- C3: JoLu Thm 3.11;
- C4: Thm 3.12, the paper's own result and the main target;
- C5: base classical data (bilinear relations, h⁰ = 0).

Proved:
- `thm24` via D1b;
- `lemma36` via grafted metrics plus G5;
- `thm12` fields by the definition of J;
- ha1 and a(0) via items 3–5 of Phase 0;
- G7 characteristic matching (item 10's characteristic part).

**Phase 1 (parallel tracks)**

- **Track A (discharges C4; the long pole, XL):**
  1. D3-S: spin (4.13) and (4.14) from Codex's cylinder kernel.
  2. D4: compact parametrix for S only, with Thm 4.3.
  3. 14a: a minimal noncompact S-operator on the cusped limit, after checking the discreteness simplification (M2), then Thm 4.5.
  4. Thm 4.2 plus r-independence.
  5. Glue (item 15, without sev).
- **Track B (discharges C5, then C2 and C1′):**
  - D1b marking, symmetry and bilinear relations (item 10);
  - G10 by iterated plumbing (M6), which makes fibres admissible bases and closes C2 via B3 R-a;
  - the Tate identification for C1′ (M1).
  - Optionally, R-b (two-node) if R-a stalls.
- **Track C (off the Thm 3.13 path): the bridge to Deligne 11.4 on X_σ.**
  - Items 4, 5, 6 and 19 with the Mumford and Faltings branches;
  - normalize Φ (fix `t` by the RR isomorphism and the actual pairing metrics).
- **Permanently cited:** C1 (Deligne 11.3) and C3 (O-relative theory), unless the user decides otherwise.

**Likely to balloon:**
- D4: uniform Volterra bounds on `Fiber`;
- 14a: noncompact infrastructure;
- D1b marking (H₁ and intersection numbers);
- G7 characteristic ↔ θ;
- G10.

Do not start D4 before Phase 0, item 4 is done, so that target shapes are fixed.

## 6. Concrete edits to ROADMAP.md

1. **Headline 3 / G9 / item 2.** Replace the repair text with the B3 derivation and options. Re-size item 2 to L, depending on 10 and 11 (fibre-level), or carry it as C2.
2. **Item 1.** Choose the J-route. Move items 4, 5, 6 and 19 to a separate "Deligne 11.4 bridge" track.
3. **Item 3.** Mark it "cited (C1)" and remove it from ★.
4. **Item 8.** Shrink to S and re-scope to "compact versus cylinder-model normalization (factor 4) in D4".
5. **Item 14.** Split into 14a (S, noncompact infrastructure plus Thm 4.2/4.5 plus r-independence) and 14b (O, cited). Note that AtlasPort is compact-only.
6. **Item 15.** Drop the sev glue. Use compact-endpoint C3 and the cusped endpoint for C4.
7. **Item 17.** New acceptance criterion: `GeometricOneNodePair` with `rfl` fields.
8. **Item 18.** "J = 0 on genus-1 plumbing fibres (Tate presentation) + ledger"; no longer depends on 4.
9. **New items:**
   - spin Polyakov on `LineAtlas`;
   - genus function;
   - h⁰ = 0 (analytic, and Riemann vanishing as cited);
   - the P¹ and torus `paperJ` tests;
   - S cusp-erasing r-independence;
   - the `theorem_3_12` docstring/shape fix.
10. **§5.** Note the "one point" nuance. Relabel the `conjKernel_sub_le` docstring.
11. **G6.** Replace "about ¼" with the exact factor and the derived shift 4 log 2.
12. **Cleanup.** Delete headline 5 and item 0. Fix the Owner column. Replace the "intermediate target" with M0.
13. **PAPER_STATUS.** Add the m4 misprints.
