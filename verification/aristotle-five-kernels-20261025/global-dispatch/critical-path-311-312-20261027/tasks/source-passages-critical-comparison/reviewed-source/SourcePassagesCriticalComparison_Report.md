# IUT III, Corollary 3.12, steps (xi-e) → (xi-f): the critical comparison, read against the supplied source

Environment: Lean 4.28.0, Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, as pinned by this project's `lean-toolchain` and `lake-manifest.json`. That is **not** your pinned 4.32. **No Lean code was written or built in this round** (see C).

Notation: `a := -|log(q)|`, `B := -|log(Θ)|` (with `B ∈ ℝ ∪ {+∞}`), `R_{≤B} := {λ ∈ ℝ : λ ≤ B}`. "vol" means the procession-normalized mono-analytic log-volume of Cor. 3.12 / Thm 3.11(i)(a).

## 0. Status summary

| Part | Status |
|---|---|
| **A** (source ledger and inference reconstruction) | **Done for the supplied passages.** All seven SOURCE blocks were read. Every inference step is cited to a page and substep (§2, §3). Results the passages only cite (Def. 3.8, Prop. 1.2, 3.2, 3.5, 3.7, 3.10, Rem. 3.9.4, Rem. 3.9.5(i)–(vi) including the ⊛-formalism, Rem. 2.4.2, IUTchI/II, [EtTh], [FrdI]) are treated as earlier inputs and were **not** read. Each place where one of them carries weight is flagged. |
| **B** (complete the comparison) | **Not completed.** The comparison does **not** follow from the supplied source properties as I extracted them. §4 gives the exact remaining implication, (DOM). §5 proves two narrow logical facts: (P1) the IPL prime-strip links cannot carry the column-normalized pilot degree; (P2) the quantitative properties extracted here, without the concrete size of the indeterminacies, leave `a ≤ B` undetermined. Neither fact refutes Cor. 3.12 or IUT. They show that the step "follows formally" in (xi-f) needs one further input, and they state that input exactly. |
| **C** (formal kernel) | **Not warranted. Nothing was produced.** The two lemmas isolated here are one-line facts about real numbers (§5), not a non-trivial kernel. The real remaining step is a source-level realization statement that cannot be stated in Lean without the unsupplied definitions. No `RequestProject/SourcePassagesCriticalComparison.lean` was created, no build was run, and no claim is made about pinned 4.32. |

Corollary 3.12, E and hJoint are **not** established by this report.

## 1. Passages actually read; transcription caveats

These are the passages read, in the excerpt form you supplied. I did not recompute the excerpt SHA256 values.

1. Thm 3.11, full statement and proof, pp. 153–159.
2. Rem. 3.11.1(i)–(viii), pp. 159–167.
3. Prop. 3.9(i)–(iv), pp. 115–118.
4. Rem. 3.9.5(vii)–(x): (Ob1)–(Ob9), (sQ1)–(sQ5), (cQ3), (cQ4), (iQ5), (fQ1), (fQ2), pp. 131–145.
5. Rem. 3.9.6 and 3.9.7, pp. 145–147.
6. Rem. 3.10.2, pp. 151–152.
7. Cor. 3.12, statement and proof (i)–(xii), pp. 173–186.

Glyph tokens: I read `[PDFGLYPH-04][PDFGLYPH-05]` only as "the ⊩-type / F^⊩×μ" decoration, `[PDFGLYPH-03]` as the "⊢"-type decoration, and `[PDFGLYPH-11]` as the symbol "⊛" whose definition the text gives (labels "0" and "⟨F*_l⟩" identified). I use no other token's meaning. Where my reading depends on these identifications, it agrees with the surrounding prose: Cor. 3.12(i) splits the F^{⊩×μ}-poly-isomorphism into a "unit portion" (F^{⊢×μ}) and a "value group portion" (F^⊩).

## 2. Corrections to my previous return

1. **The approximate-witness condition was the conclusion restated.** Under output-fill, the condition "for every ε > 0 some output has vol ≥ a − ε" is equivalent to `a ≤ B`. Proving that equivalence did not advance the comparison. Below, (DOM) is stated as the remaining *source* implication, with what it would have to be derived from. It is not offered as progress.
2. **The `Rel → vol` property was mislabeled.** My hypothesis `Rel(x,y) → vol(y) ≤ vol(x)`, with `Rel` symmetric and quantified universally, forces `vol(x) = vol(y)` on related pairs. It was an equal-volume hypothesis, not a weaker one-way source result. §5 (P1) shows that this equal-volume property is in fact **inconsistent** with the supplied source when applied to the IPL prime-strip links.
3. **The determinant normalization was guessed, not read.** I withdraw it. The supplied treatment is in §3, rows N1–N6. No division by rank or tensor degree occurs in the source. What the source says is: det^{⊗M} with M a uniquely determined positive integer (Ob3-2), weights given by products of N_v (Ob3-1-1), tensoring with the inverse "determinant" of the structure sheaf (Ob3-1-2), and tensor-power-twist indeterminacies with no effect on log-volume estimates (Ob4-3). Global degree equals log-volume only "relative to a suitable normalization" (Prop. 3.9(iii); Ob3-3, "suitable normalization factors"), which the supplied text does not make explicit.
4. **The old toy was too weak.** The universal relation with outputs (−∞, 0] and input 1 does not model the composed Kummer/evaluation link, full poly-isomorphisms, the pilot rigidification, the SHE closed loop or APT. It is not used here. The weaker model in §5 (P2) lists exactly which source properties it omits.

## 3. Source ledger: what each cited result supplies

"Fixed / varies / forgets" follows the source's own words.

### 3a. Inputs from Thm 3.11 and Prop. 3.9

| # | Source (page, substep) | What it supplies to (xi) | What it does **not** supply |
|---|---|---|---|
| T1 | Thm 3.11(i), pp. 153–155 | An algorithm in the procession Prc(n,◦D^⊢_T), functorial in isomorphisms of processions, producing ⁿ'◦R_LGP: (a) tensor packets I^Q(S_{j+1}; …) with procession-normalized log-volumes, (b) splitting monoids, (c) number fields M_MOD and the global Frobenioids F_MOD, F_mod and their realifications, whose global degrees "may be computed by means of the log-volumes of (a)". All up to (Ind1) (automorphisms of the procession) and (Ind2) (independent copies of Ism, or of the order-2 automorphisms, on each direct summand of each of the j+1 tensor factors). Permutation symmetries give poly-isomorphisms n,◦R_LGP ≅ n',◦R_LGP. | Any statement relating vol of an output region to the degree of the **codomain** q-pilot. The size of the (Ind2) enlargement (Ism is defined in Prop. 1.2(vi), not supplied). |
| T2 | Thm 3.11(ii), pp. 155–156 | Kummer isomorphisms between the coric data (n,◦) and each (n,m). (a) is compatible with log-volumes. Across m, (a) is "upper semi-compatible" (Ind3): inclusions at nonarchimedean places, surjections at archimedean ones (Prop. 3.5(ii), not supplied). Finally, (a) is "[precisely!] compatible … with the respective log-volumes" along the log-links (Prop. 3.9(iv)). The MOD isomorphisms are mutually compatible along log-links; the mod ones are not. | Any comparison across the Θ-link (that is Thm 3.11(iii)). |
| T3 | Thm 3.11(iii)(a)–(d), pp. 156–159 | Compatibility of the Kummer isomorphisms, poly-isomorphisms and evaluation maps with the horizontal arrows, in the form "stabilized/equivariant/functorial with respect to arbitrary automorphisms of domain and codomain", up to (Ind1)–(Ind3). | A degree or volume statement. The compatibility is functoriality under **full** poly-isomorphisms of F^{⊢×μ}-prime-strips, i.e. under all their automorphisms. |
| P1 | Prop. 3.9(i), (ii), pp. 115–117 | Packet and procession normalizations: p_v-scaling adds −log p_v; e-scaling adds 1; the procession normalization averages over capsules. The mono-analytic log-volumes are "constructed via a functorial algorithm from the D^⊢-prime-strips", hence preserved by isomorphisms of D^⊢-prime-strips and by the 0,◦ ≅ 1,◦ permutation poly-isomorphisms. | — |
| P2 | Prop. 3.9(iii), p. 117 | The global log-volume on M(I^Q(A F_{V_Q})) (zero at all but finitely many v_Q) is invariant under M_MOD and under permutations of A. For J in F_mod, global log-volume = degree of the arithmetic line bundle, "relative to a suitable normalization". | The explicit normalization constant. |
| P3 | Prop. 3.9(iv), p. 117 | Compatibility of log-volumes along log-links (vertical arrows). | Anything about Θ-links (horizontal arrows). |

### 3b. Inputs from Remarks 3.9.5–3.9.7, 3.10.2 and 3.11.1

| # | Source (page, substep) | What it supplies to (xi) | What it does **not** supply |
|---|---|---|---|
| R96 | Rem. 3.9.6, p. 145 | Log-link compatibility implies compatibility of product formulas, hence of global degrees, across the **log-link**. | The same across the Θ-link. |
| R97 | Rem. 3.9.7, pp. 145–147 | The log-volume of relatively compact E is the infimum over E* ⊇ E, possibly −∞, or equivalently an inverse system of finite-volume regions. Almost all components may be taken to be I(·) = O(·), of zero volume. | — |
| D | Rem. 3.10.2, pp. 151–152 | Commutative diagram: the env → gau → LGP → lgp F^{⊩×μ}-prime-strips at (n,◦) (upper row) and at (n,m) (lower row). Vertical arrows are Kummer isomorphisms. Each lower arrow is the conjugate of the corresponding upper arrow by the vertical arrows. | — |
| IPL | Rem. 3.11.1(iii), pp. 160–161 | The output is linked to the input q-pilot prime-strip "equipped with its rigidifying arithmetic holomorphic structure" by **full poly-isomorphisms** of F^{⊩×μ}-prime-strips induced by the algorithm. Explicitly (p. 161) the link is: inverses of the first two lower arrows of D, then the first vertical arrow (Kummer), then the three upper arrows (evaluation). The evaluation portion gives a construction of the global realified Frobenioid portion "together with various possibilities … for the 'further rigidification' determined by the pilot object", under sign conditions (Rem. 2.4.2(iv),(vi), not supplied) and taking Rem. 3.9.6 and 3.9.7 into account. | That the "further rigidification" of any one possibility equals, or bounds, that of the input. Only *possibilities* are asserted. |
| SHE | Rem. 3.11.1(iii), p. 161 | The construction and the output are expressible relative to both the domain and the codomain arithmetic holomorphic structures. This is "a slightly more concrete way" of saying that the chain of (sub)quotients in Rem. 3.9.5(viii),(ix) forms a closed loop. | A numerical statement. |
| APT/HIS | Rem. 3.11.1(iv),(v), pp. 162–163 | APT: the transport is not a set-theoretic function on regions. "Possible regions" "cannot necessarily be directly compared" with codomain structures, and further techniques (Rem. 3.9.5(vii)) are required. HIS: Cor. 3.12 uses only qualitative aspects. **The input is "solely an F^{⊩×μ}-prime-strip, regarded up to isomorphism."** The explicit log-volume computation is postponed to IUTchIV. | — |
| Q-λ | Rem. 3.11.1(ii), pp. 159–160 | The theory is "essentially unaffected" if the codomain q-pilot is replaced by the q^λ-pilot, for an integer λ > 1. | — |
| TOY | Rem. 3.11.1(vi)–(viii), pp. 163–167 | The naive example {q^{λ^n}}_{n∈ℤ}: IPL and SHE hold formally, but the example is useless for volume estimates. Genuine theory: value groups rigid, unit groups subject to (Ind1)–(Ind3), and the additive/multiplicative intertwining is used through log-Kummer. | — |

### 3c. Rem. 3.9.5(vii)–(x): hulls, determinant normalization and the closed loop

| # | Source (page, substep) | What it supplies to (xi) | What it does **not** supply |
|---|---|---|---|
| Ob1–Ob2 | Rem. 3.9.5(vii), p. 131 | Possible images are regions in tensor packets of log-shells. The q-pilot arises as an ideal in O_k^mdl, which has no canonical generator. The hull φ(P) is O_k^×-stable and defines the local part of an arithmetic vector bundle. | — |
| N1 | Ob3, Ob3-1-1 | det of the hull, using positive tensor powers weighted by products of N_v. | — |
| N2 | Ob3-1-2 | Tensor with the inverse "determinant" of the structure sheaf (ramification adjustment). "Routine details left to the reader." | — |
| N3 | Ob3-2 | det^{⊗M}, where M is the uniquely determined positive integer with det^{⊗M}(line bundle ⊗ O) = (line bundle)^{⊗M}. M may be taken sufficiently divisible, so that local outputs are trivial (stack-theoretic twists at V^bad). | — |
| N4 | Ob3-3 | The degree of det^{⊗M}(hull) can be read, "by working with suitable normalization factors", as the log-volume of the hull, so this step can be omitted when only computing log-volumes. | The factors themselves. |
| N5 | Ob4, Ob4-1–Ob4-3 | The comparison is with the **M-th tensor power of the q-pilot**. The naive Frobenius functor of degree M relates the tensor-power Frobenioids to the non-tensor-power ones. Reconstruction gives tensor-power-twist indeterminacies, "no substantive effect" on log-volume estimates. | — |
| N6 | Ob5 | Independence of the choice of possibility: work with φ(P_B) for the bounded family P_B = {P_β}, and apply the ⊛-formalism (Rem. 3.9.5(v), not supplied) compatibly to φ(P_B), det^{⊗M}(φ(P_B)) and μ^log(φ(P_B)). | — |
| Ob6 | — | Hull-approximants Ξ(P), Φ(P). Independence forces μ^log(H_{Φ(P)}), which can exceed μ^log(P). | — |
| Ob7 | — | The F^{⊢×μ} portion (G_v and units) cannot be dropped. Étale-like units alone over-constrain. | — |
| Ob8 | — | Comparable objects are obtained only through log-Kummer in the codomain column, so they are subject to arbitrary iterates of the log-link. | — |
| Ob9 | — | Passing to realified semi-simplifications gives a bijection of hull log-volumes across the log-link. Ob9-1: once comparability is reached, the tensor-power-twist, ⊛ and log-iterate indeterminacies are only compatibility conditions for coarse invariants. | — |
| sQ | Rem. 3.9.5(viii), pp. 139–141 | Order of operations: (sQ1) Kummer detachment → (sQ2) Galois evaluation → (sQ3) hull, det^{⊗M}, ⊛ → (sQ4) vertical-shift adjustment by log-Kummer in the codomain column → (sQ5) log-volume. The goal is to "compute the projection of the Θ-intertwining onto the q-intertwining"; this "amounts, essentially tautologically, to the inequality". | — |
| cQ/iQ | Rem. 3.9.5(ix), pp. 141–144 | (cQ3), (cQ4): hull determinants and vertical-shift adjustments are compatible with F^{⊢×μ} data (G_v, units). (iQ5): log-volume forgets them. **Closed loop:** q-pilot strip → Θ-link → (sQ1),(sQ2) poly-isomorphisms (diagram D, IPL) → (sQ3),(sQ4) "forms a closed loop, i.e., up to the introduction of the 'formal quotient indeterminacies'". The result is a strip "simultaneously equipped with two intertwinings: the Θ-intertwining, up to indeterminacies, and the q-intertwining". Skipping (sQ3) or (sQ4) breaks the loop. | — |
| x | Rem. 3.9.5(x), pp. 144–145 | One must work with arithmetic line bundles: rank > 1 needs additive structure, and the Θ-link is not additive. Norm-to-Q fails Galois equivariance. | — |

### 3d. The steps of Cor. 3.12 itself

| # | Source (page, substep) | What it supplies to (xi) | What it does **not** supply |
|---|---|---|---|
| C-start | p. 174 | WLOG B < 0, since a < 0. B is finite by compactness of 1,◦U_{j,v_Q} ("easily verified"). One may restrict to possible images interpretable as an F^⊩-prime-strip (Rem. 2.4.2, 3.9.6, 3.9.7; IPL). | — |
| C(i) | p. 175 | The Θ-link is a full poly-isomorphism 0,0F^{⊩×μ}_LGP ≅ 1,0F^{⊩×μ}: unit portion F^{⊢×μ}, value-group portion F^⊩. **The value-group portion maps Θ-pilot objects at (0,0) to q-pilot objects at (1,0).** | — |
| C(ii)–(ix) | pp. 175–180 | The value-group cyclotomes are insulated from Aut_{F^{⊢×μ}} indeterminacies ([EtTh]; κ-coric). Use a single Θ-link. Units are vertically shifted. Mono-analytic log-shells serve as multiradial containers. Fmod versus FMOD roles. | — |
| C(x) | pp. 180–181 | Procession-normalized log-volumes are invariant under (Ind1),(Ind2) and "convert (Ind3) into an inequality [from above]". They are compatible with log-Kummer arrows. | — |
| xi-a | p. 181 | The Θ-link is a gluing under which the Θ-pilot at (0,0) **corresponds** to the q-pilot at (1,0). | — |
| xi-b/c | pp. 181–182 | Output possibilities in 0,◦U ≅ 1,◦U (permutation symmetry), satisfying IPL and SHE. The F^⊩ part of the IPL link is "precisely (full poly-)isomorphisms of F^⊩-prime-strips"; the F^{⊢×μ} part is complicated by (Ind1)–(Ind3). Only IPL, SHE and APT are used; HIS is "temporarily forgotten". | — |
| xi-d | p. 183 | Hull, then det^{⊗M}, then normalized log-volume of **both** the hull 1,◦Ū and the q-pilot region in 1,◦U^Q give the comparable objects R_{≤B} and a. Log-Kummer in column 1 corrects the vertical shift. | — |
| xi-e | pp. 183–184 | "Expressibility relative to the 1-column arithmetic holomorphic structure" amounts precisely to "expressibility via operations … valid even when subject to the condition that the pilot-object log-volume associated to the input data … be equal to the fixed value a". Conclusion: the possible output log-volumes R_{≤B} are linked via F^⊩-isomorphisms to a. | — |
| xi-f | p. 184 | The construction of R_{≤B} "constitutes … a construction [perhaps only up to some sort of 'approximation' …] of the pilot-object log-volume of the input data". Then `a ∈ R_{≤B}` and `a ≤ B` "follow formally". | — |
| xi-g | pp. 184–185 | Two "tautologically equivalent ways to compute the log-volume of the q-pilot at (1,0)" (Fig. 3.8). | — |
| xi-h | p. 185 | The argument depends essentially on [EtTh]. The analogous argument for N-th tensor powers of Θ-pilots (N ≥ 2) would give sharper inequalities, which "are known to be false". | — |
| xii | pp. 185–186 | Θ-link isomorphisms of Frobenioids preserve only isomorphism classes. Local-only treatment gives p_v^N ambiguities, avoided by the global FMOD and its realification. | — |

### 3e. Fixed, varying and forgotten data, in order

**Fixed throughout:**
- the abstract input F^{⊩×μ}-prime-strip, up to isomorphism (Rem. 3.11.1(v));
- the column-1 rigidification of that strip (q-intertwining; coric, Rem. 3.11.1(ii));
- the value-group F^⊩ portion, linked only by isomorphisms (xi-b), with no indeterminacy (Rem. 3.11.1(viii));
- the étale-like G_v, rigidified as quotients of Π_v (Rem. 3.9.5(ix)).

**Varying:**
- unit portions, under (Ind1)–(Ind3);
- the choice of possibility (the ⊛ quotient);
- tensor-power twists (Ob4-3);
- iterates of the log-link (Ob8).

**Forgotten, in this order:**
- (sQ1) forgets the Frobenius-like structure;
- (sQ2) evaluation;
- (sQ3) forgets which possibility, and the non-hull shape;
- (sQ4) forgets the vertical position;
- (sQ5) forgets G_v and the units (iQ5), keeping only a real number.

## 4. The central inference and the exact remaining implication

### 4a. Where expressibility is supposed to turn into membership

The **only** sentence in the supplied text that turns "the algorithm is executable while a is fixed" into a statement about output *volumes* is the (xi-f) clause:

> the construction of `R_{≤B}` … constitutes, in particular, a construction [perhaps only up to some sort of "approximation"] of the pilot-object log-volume of the input data, namely a.

Neither (xi-e) nor IPL, SHE or the closed loop states this as a separate property:
- (xi-e) says that the operations stay well defined under the constraint "vol(input pilot) = a". That is a statement about the *domain of validity* of the operations, not about their values.
- IPL gives links by full poly-isomorphisms of F^⊩-prime-strips.
- SHE gives executability in both structures.
- The closed loop gives comparability of the endpoint objects, up to formal quotients.

The (xi-g) restatement ("two tautologically equivalent ways") repeats the (xi-f) clause and does not add a reason for it. So (xi-f) needs an extra hypothesis, (DOM) below.

### 4b. The objects being compared

- **Container:** 1,◦U^Q = ∏_{j,v_Q} I^Q(S_{j+1}; 1,◦D^⊢_{v_Q}), with the procession-normalized log-volume vol. vol is monotone under inclusion, as is implicit in the infimum definition of Rem. 3.9.7.
- **The possible images:** 𝒫 is the family of possible images of the Θ-pilot. Each is obtained from the actual Kummer image R_Θ ⊆ 0,◦U^Q, transported by 0,◦ ≅ 1,◦, by the (Ind1)–(Ind3) moves. B = vol(φ(∪𝒫)), the hull of the union.
- **The q-pilot region:** R_q ⊆ 1,◦U^Q is the region representing the q-pilot at (1,0), obtained through column-1 log-Kummer. a = vol(R_q).
- **Normalization:** after det^{⊗M} both sides are degrees of objects in the same codomain global realified Frobenioids. Both are scaled by the same positive integer M (N3, N5) and read back as vol by the same "suitable normalization" (N4, P2). Tensor-power twists and log-iterates do not change vol (Ob4-3, Ob9-1, P3, R96). Whatever the unsupplied normalization constants are, the transfer is order-preserving **provided the same increasing normalization is applied to both sides**, which (xi-d) states. So the normalization does not affect the direction of the inequality. Its exact form is not needed for the order comparison, and I do not guess it.

### 4c. Weakest sufficient conclusion and the remaining implication

`a ≤ B` follows from monotonicity as soon as the following holds. I state it as the needed source property, not as an assumption I am adding.

> **(DOM) Domination of the q-pilot by the multiradial output.**
> - *Region form:* there is a region R' ⊆ 1,◦U^Q with vol(R') ≥ a and R' ⊆ φ(∪𝒫). The relation between R' and R_q may hold only up to the volume-preserving formal indeterminacies (tensor-power twist, ⊛, log-link iterates, (Ind1), (Ind2)).
> - *Frobenioid form:* the M-th tensor power of the q-pilot object, carried around the closed loop of Rem. 3.9.5(ix), admits a linear structure morphism into det^{⊗M}(φ(P_B)), i.e. it is an object of the ⊛-category (lc1) over det^{⊗M}(φ(P_B)).
> - *Weakest form (an inverse system, Rem. 3.9.7):* for every ε > 0 some hull-approximant of an output possibility has vol ≥ a − ε.

Proof that (DOM) suffices:
1. If B = +∞, then `a ≤ B` holds trivially in ℝ ∪ {+∞}.
2. Otherwise vol(R') ≤ vol(φ(∪𝒫)) = B by monotonicity, so a ≤ vol(R') ≤ B. In the inverse-system form, a − ε ≤ B for every ε, hence a ≤ B.
3. In the Frobenioid form, a linear morphism does not decrease degree (with the source's convention that subregions have smaller log-volume). Then M·a ≤ M·B by N3/N4, and M > 0 gives a ≤ B.

Finiteness of B is a separate claim. It rests on the compactness assertion at the start of the proof together with R97(i), and is not needed for the inequality.

An exact equal-volume witness is **neither needed nor possible in general**; see (P1′) below.

**Remaining implication (exact form):**

> [Thm 3.11(i)–(iii), together with (Ind1)–(Ind3) as defined in Prop. 1.2(vi),(vii) and 3.5(ii); IPL as the specific composite of Rem. 3.10.2; SHE as the closed loop of Rem. 3.9.5(ix) through (sQ1)–(sQ4); Prop. 3.9(i)–(iv); Rem. 3.9.6, 3.9.7; N1–N6] ⟹ (DOM).

An equivalent quantitative form follows from the elementary fact in §5: write t := vol(R_Θ), the volume of the actual, un-indeterminate image of the Θ-pilot. Then (DOM) holds if and only if

> vol(φ(∪𝒫)) − t ≥ a − t.

That is, the enlargement caused by (Ind1)–(Ind3) together with the hull must be at least a − t. The supplied proof of Cor. 3.12 contains **no** derivation of this from the definitions of the indeterminacies. Its explicit evaluation is postponed to IUTchIV (Rem. 3.11.1(iv)).

### 4d. What would establish (DOM)

One would need a *realization/conservativity* statement for the closed loop. It must say that the loop is not just closed as a loop of full poly-isomorphisms of prime-strips, but carries the q-pilot *object* (with its column-1 rigidification) into the ⊛-category over det^{⊗M}(φ(P_B)). In other words, the "further rigidification" possibilities produced by the evaluation step of IPL (p. 161) include, or dominate, the q-rigidification.

The supplied text asserts closure "up to formal quotient indeterminacies" (p. 143) and "various possibilities for the further rigidification" (p. 161). It does not state that the q-rigidification is among or below those possibilities. (P1) and (P2) show that this cannot be obtained from degree invariance of the links or from the qualitative properties alone. It would have to come from the concrete Ind/Ism structure and the [EtTh]-based insulation of the value group (C(ii), xi-h), and that material is not supplied.

## 5. Two facts proved here, and what they do and do not show

Both are elementary. Each lists the source inputs it uses.

**(P1) The IPL / Θ-link prime-strip isomorphisms do not carry the column-normalized pilot degree.**

Inputs:
- C(i) and xi-a: the value-group portion maps the Θ-pilot at (0,0) to the q-pilot at (1,0).
- Q-λ: the same gluing with the q^λ-pilot in the codomain (integer λ > 1) is admissible, with the domain side unchanged.
- P2/Prop. 3.9(iii): degree = log-volume in each column.
- The log-theta-lattice's Hodge theaters share the same initial Θ-data, so the q-pilot has the same normalized degree a in every column, and the q^λ-pilot has degree λa.

Suppose the F^⊩ links preserved this degree. Let d be the column-0 degree of the Θ-pilot; it depends only on column 0. Then d = a from the original link and d = λa from the modified link. So a(λ − 1) = 0, i.e. a = 0, contradicting |log(q)| > 0.

Hence no faithful reading can turn IPL into "output pilot volume = input pilot volume". This is why my previous equal-volume hypothesis (correction 2) was not just strong but inconsistent with the source.

**(P1′) No exact equal-volume witness is possible in general.**

B depends only on the *isomorphism class* of the input strip (Rem. 3.11.1(v)). The q-pilot strip and the q^λ-pilot strip are isomorphic abstract strips, since both are glued to the same domain strip by full poly-isomorphisms. So the same B must serve inputs of pilot volume a and λa ≠ a. Any valid conclusion is therefore one-sided: (DOM) / `a ≤ B`, which is consistent because λa < a for a < 0. The one-sidedness matches the source restricting to λ > 1.

**(P2) The quantitative properties extracted here leave `a ≤ B` undetermined.**

Take any real numbers a < 0, t, and δ ≥ 0. Interpret:
- volumes as real numbers, with monotone vol;
- (Ind1) and (Ind2) as volume-preserving;
- (Ind3) as producing only enlargements (upper semi-compatibility), with total hull enlargement δ, so that B = t + δ;
- the Kummer isomorphisms, the permutation symmetry, the log-links and the product formula as volume-preserving (P1, P3, R96, T2);
- det^{⊗M} as scaling both sides by M (N3–N5);
- the IPL links as degree-agnostic isomorphisms, which (P1) shows they must be.

All these properties hold for every choice of (a, t, δ), and `a ≤ B` holds exactly when δ ≥ a − t.

Two properties are not represented in this model and are the only place the answer could come from:
- (i) the concrete definition of the indeterminacies (Prop. 1.2(vi),(vii), Prop. 3.5(ii); not supplied), which fixes δ;
- (ii) the theta-value HIS (Rem. 3.11.1(i): values q^{j²}), which fixes t.

So this is a proven insufficiency **only of the package without (i) and (ii)**. It is not a counterexample to Cor. 3.12, nor to the full Thm 3.11 with its concrete indeterminacies.

On the natural reading of Rem. 3.11.1(i), the theta values have j ≥ 1 and l* ≥ 2 (the supplied text gives no numerical value). Then t < a, so the inequality is not automatic: it needs δ ≥ a − t > 0. If instead t ≥ a, the corollary would follow trivially, because the actual image is one of the possibilities and the hull is monotone.

**Source-internal consistency check (xi-h).** (xi-b) says the step uses only the qualitative IPL, SHE and APT. (xi-h) says the conclusion depends essentially on [EtTh], and that the N-th-power analogue would give false inequalities. Both statements fit only if the indispensable input is a property *beyond* IPL, SHE and APT as stated, one that is sensitive to the HIS and to the indeterminacy sizes. That is exactly (DOM) in the quantitative form of §4c. I record this as a pointer to where the remaining work lies, not as a refutation.

**Naive-example check (Rem. 3.11.1(vi)–(viii)).** In the toy {q^{λ^n}}_{n∈ℤ}, (DOM) holds for free, because q itself (n = 0) is a member of the family: realization by forced identification. The output volumes −λ^n|log q| approach 0 from below as n → −∞, so the hull volume is ≥ 0 and the resulting bound is vacuous.

This separates the two regimes correctly:
- in the toy, realization comes from the value-group indeterminacy, and B ≥ 0 makes the bound useless;
- in the genuine theory the value groups are rigid (Rem. 3.11.1(viii)), so any realization must come from the unit-portion indeterminacies enlarging the volume, and only by a bounded amount. That is the non-vacuous quantitative statement δ ≥ a − t.

So the reading of IPL and SHE used here sorts the toy correctly: it is formally fine and quantitatively useless.

## 6. Answers to the specific questions

- **Is the global degree / pilot rigidification preserved well enough through the SHE loop to give the column-1 bound?** Not by anything supplied.
  - The loop is closed as a loop of **full** poly-isomorphisms, up to formal quotients (cQ3, cQ4, Ob9-1). That gives *comparability*: the endpoint objects lie in the codomain Frobenioids.
  - Its first leg (the Θ-link) cannot preserve the column-normalized pilot degree (P1). So following degrees around the loop gives only t ≤ B, which is automatic.
  - To get a ≤ B one needs (DOM), an object-level statement about where the q-pilot lands. The supplied text does not state it.
- **Which inference converts expressibility into membership?** Only the (xi-f) clause quoted in §4a. It is asserted, not derived.
- **APT warning.** It is respected: no region is moved by a set-theoretic function. Every step above compares volumes of regions in one container (1,◦U^Q), or degrees in one Frobenioid, after the source's own (sQ1)–(sQ4). No volume invariance is applied to the Θ-link, and no alien ring structures are identified.
- **B = +∞.** The inequality is trivial in that case. Finiteness is a separate compactness claim (C-start, R97).

## 7. Smallest next step

Obtain and read the definitions of the (Ind2) action (Prop. 1.2(vi),(vii): Ism and the order-2 automorphisms) and of (Ind3) (Prop. 3.5(ii)), together with the ⊛-formalism of Rem. 3.9.5(v),(vi). Then decide **one** statement: whether, for the actual R_Θ at a single bad place and a single label j, the hull of its (Ind1)–(Ind3)-orbit contains (an Ind/log-iterate translate of) the region representing the q-pilot, or at least has local log-volume ≥ that region's. That is (DOM) localized.

If it holds at each (j, v_Q), it gives (DOM), provided the per-place volumes sum over v_Q and average over j in the same way on both sides (P1, P2, R97). If it fails at some place, the failure is a precise local obstruction that respects every source property in §3. Only once one of these two outcomes is settled would a Lean kernel (C) be justified, and it should then encode that local containment statement, not a further order-theoretic lemma.
