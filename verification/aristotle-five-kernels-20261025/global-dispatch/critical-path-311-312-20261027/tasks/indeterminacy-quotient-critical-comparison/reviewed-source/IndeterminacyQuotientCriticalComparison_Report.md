# IUT III, Theorem 3.11 → Corollary 3.12, step (xi-e) → (xi-f): indeterminacies, hulls and the `E upper S` quotient

**Environment.** Lean 4.28.0 (commit `7e01a1bf5c70`), Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, as pinned by this project's `lean-toolchain` and `lake-manifest.json`. This is **not** your pinned 4.32. Nothing here claims verification under 4.32, nor original E/hJoint, nor completion of Corollary 3.12.

**Labels.** **[S]** marks a statement quoted or closely paraphrased from a supplied passage, with page and clause. **[D]** marks an argument of mine. **[L]** marks a [D] that is also checked in Lean (§6).

**Notation.**
- `a := −|log(q)|` is the log-volume of the q-pilot at (1,0).
- `B := −|log(Θ)|` is the log-volume of the hull `1,◦Ū = φ(P_B)` of the possible output regions.
- `R_q` is the region in `1,◦U^Q` that represents the q-pilot at (1,0) through the column-1 log-Kummer correspondence.
- `π_S : E → E^S` is the `E upper S` quotient, and `⋆_S` its distinguished point.

## 0. Outcome

| Part | Outcome |
|---|---|
| **A.** Ledger for Ind2, Ind3, hulls/approximants, Rss and `E^S` | **Done** (§2). Source statements are separated from my own arguments. Ism is derived to be measure-preserving element by element **[L]**. The lattice clause controls orbit unions only from above **[L]**. Ind3 is a literal containment in log-shells. The conditions for `Ξ ≠ ∅` are stated exactly. |
| **B.** Trace of the q-pilot, and the quotient-to-bound principle | **Principle proved [L]:** a literal subset has image `{⋆_S}` exactly when it is nonempty and contained in `S`; then its volume is at most `vol(S)`. The same bound holds for a formal inverse system of nonempty subsets of `S`. Equality of two arbitrary quotient images gives **no** bound. **Discharge for the genuine q-pilot: not obtained.** The supplied text establishes `{⋆}`-membership for unit images in log-shells (Prop. 3.5(ii)) and for the possibilities themselves (`P_β ⊆ φ(P_B)`). It states nothing of the kind for `R_q` or for `(q-pilot)^{⊗M}`. |
| **C.** Complete the comparison? | **Not completed.** §5 states one unresolved implication. The decisive point is a reading ambiguity in the closed-loop sentence (IUT III p. 143). On one reading (R2) the target follows from the proved principle. On the other (R1) I cannot derive it. This is **my inability to complete the derivation, not a proved source-level obstruction.** |

## 1. Corrections 1–6, acknowledged

1. **(P1′) is withdrawn.** Invariance of B under isomorphic input strips does not rule out an exact equal-volume witness. A single output bound can contain several witnesses: with `a = −1`, `λa = −2`, `B = 0`, the outputs `(−∞, 0]` contain both volumes. The conditional (P1) only says that not *every* link can preserve one fixed column-normalized degree. It says nothing against the existence of *one* suitable realization, which is exactly what §4–§5 now isolate.
2. **No local-to-global transfer is assumed.** The previous §7 ("decide (DOM) per place") silently strengthened the target. Below, local domination with exactly compatible weights is used only as a **sufficient** condition, and is proved as such (§4.3). Necessity is not claimed. A failure at one place or label is never treated as a global obstruction. The global product formula, archimedean places, labels and capsules stay in the target (§4.4).
3. **Renaming is not progress.** "(DOM)" and its form `vol(φ(∪𝒫)) − t ≥ a − t` were target-equivalent. Here they are not presented as discharged premises. The new principle (§4.1) is proved from the definition of `E^S`. I then say plainly that its hypothesis, for the q-pilot, is **equivalent** to literal containment. It therefore discharges nothing unless the source supplies that containment.
4. **IUTchIV's postponement proves nothing.** Postponing explicit estimates to IUTchIV does not show that the qualitative inference in III is unavailable. That inference is not used in this report.
5. **(P2) is withdrawn as an obstruction argument.** The toy package left out the concrete indeterminacies and theta inputs. It proves neither that the actual statements are insufficient nor that they are inconsistent. No toy model is used below.
6. **APT and the quotient are not set-theoretic inclusions.** APT is not an arbitrary transport of regions, and the `E^S` / formal inverse-system operations are not inclusions or volume-reflecting equivalences by definition. I do not lift quotient equality to region containment, nor the reverse, except through the exact equivalence proved in §4.1, which applies only to *literal* subsets of `E`.

## 2. Passages read; transcription notes

All nine supplied blocks were read in full:
1. III Prop. 1.2 (pp. 30–35);
2. III Rem. 1.2.2 (pp. 35–39);
3. II Ex. 1.8(iv) (pp. 38–39);
4. II Def. 4.9 (pp. 153–158);
5. III Prop. 3.5 (pp. 103–106);
6. III Rem. 3.9.4 (pp. 120–126);
7. III Rem. 3.9.5(i)–(vi) (pp. 126–131);
8. III Rem. 3.9.5(ix) (pp. 141–144);
9. III Cor. 3.12 (xi-d)–(xii) (pp. 183–186).

I did not recompute the excerpt SHA256 values.

**Glyphs.**
- In III, `[III-GLYPH-03]` is read as the "⊢" decoration and `[III-GLYPH-04][III-GLYPH-05]` as "⊩" (as in `F^{⊢×μ}`, `F^{⊩×μ}`).
- In II, `[II-GLYPH-03]` is read as "⊢", `[II-GLYPH-04]` as the "⊩" in `O^⊩`, `O^{⊩×μ}`, and `[II-GLYPH-02]` as the monoid decoration in `O^▷`.
- In Rem. 3.9.5(v), `[III-GLYPH-17]` in the defining display is read as disjoint union, consistent with your transcription.
- The formalism's own symbol is blank in the extraction (" -formalism", " -category"). Following your transcription, I call it the `E^S` formalism. My earlier name "⊛" referred to this definition.

None of my conclusions depends on any other glyph.

**One source claim I did not fully verify.** Rem. 3.9.5(vi) says distinct hulls `H₁ ≠ H₂` have equal images in `E^{φ(P)}` iff `H₁, H₂ ⊆ φ(P)` ("one verifies easily"). I proved the general characterization of equal images (§4.1(Q2)), which gives "⇐". The "⇒" direction for direct-product hulls is taken from the source.

## 3. Part A: ledger

### 3.1 Ind2 = Ism (II Ex. 1.8(iv); II Def. 4.9(i)–(v); III Prop. 1.2(vi)–(viii))

- **[S] Definition (II p. 39).** `Ism(G)` is the compact group of G-equivariant automorphisms of `O^{×μ}(G)` that, for every open `H ⊆ G`, preserve the lattice in `O^{×μ}(G)^H` determined by the image of `O^×(G)^H`. It contains the image of `Ẑ^× ↠ Z_p^×`.
- **[S] Kummer structures (II pp. 154, 156).**
  - A ×μ-Kummer structure is an Ism-orbit of isomorphisms `O^{×μ}(G) ≅ O^{×μ}(A)`. It "determines and is uniquely determined by" the lattices `{I_H^κ(A)}_H`.
  - At bad and good nonarchimedean `w`, the unique `Ẑ^×`-orbit `κ_w^{⊢×}` induces an Ism-orbit `κ_w^{⊢×μ}`.
  - At archimedean `w`, the Kummer structure is a system of surjections `(D_w^⊢)^× ↠ O^{×μ_N}(A)`, well defined up to the unique nontrivial automorphism of `(D_w^⊢)^×`.
- **[S] Mono-analytic log-shells (III Prop. 1.2(vi)–(viii)).**
  - At `v ∈ V^non` there is an Ism-orbit of isomorphisms `log(D_v^⊢) ≅ log(F_v^{⊢×μ})`. At `v ∈ V^arc` there is a poly-isomorphism up to independent `{±1}` on each direct factor.
  - These are "compatible … with the respective log-shells, and the respective log-volumes".
- **[D][L] Each Ism element preserves Haar measure.** Take `V = log(D_v^⊢)^H` with its `Q_p`-structure. Take `Λ` to be the lattice, a nonempty compact open subgroup (cited: AbsTopIII Prop. 5.8; not supplied). Any topological automorphism `g` with `g⁻¹Λ = Λ` has Haar modulus 1, so `μ(gX) = μ(X)` for every `X` (`measure_image_eq_of_preserves`). This gives the source's log-volume compatibility directly from the lattice clause.
  - The same lemma applies to independent Ism actions on the tensor factors of a packet, with `Λ` the tensor-product lattice. (Ind2 acts on each tensor factor independently, as recalled from Thm 3.11, read last round.)
- **[D][L] What Ism does not do.** Ism is not a real enlargement parameter, and it does not raise the volume of any single region. Its only possible effect on B is through the hull of the *union* of an orbit, which can exceed the volume of each member. That effect is bounded **above**: if every `g ∈ Γ` stabilizes `W` and `R ⊆ W`, then `μ(⋃ g R) ≤ μ(W)` (`measure_orbit_union_le`).
  - **[D]** The scalars `Z_p^× ⊆ Ism` stabilize every hull `λ·O`, so any enlargement comes only from non-scalar elements. Which non-scalar elements are in `Ism(G)`, i.e. which `G`-equivariantly extendable lattice automorphisms exist, is **not decided here**.
  - So the Ism definition supplies no **lower** bound on B in terms of `a`.

### 3.2 Ind3 (III Prop. 3.5(ii); Rem. 1.2.2(i)–(iv))

- **[S] (a) Nonarchimedean.** `I(S_{j+1}; F(n,◦D)_{v_Q})` contains the images of the Galois-invariant units of `(Ψ_cns(n,m F)_{|t|})^×_v`, for `v | v_Q` and `|t| ≤ j`, under (1) the tensor product of Kummer isomorphisms and (2) the same pre-composed with the m′-th log-link iterates, m′ ≥ 1.
- **[S] (b) Archimedean.** The closed unit ball contains the images of the units and of the radius-π balls. Such a ball contains a subset that surjects onto the part of the unit group where the iterate is defined.
- **[S] (c) Bad places.** The actions of the splitting monoids `Ψ^⊥_FLGP` are related across log-links only through root-of-unity indeterminacies, i.e. "addition by zero — no indeterminacy" at m+1.
- **[S] Rem. 1.2.2(i), (iii), (iv).** Concretely, `O_k^▷ ⊆ O_k ⊆ I_k` and `log_k(O_k^×) ⊆ I_k` (nonarchimedean), and `O_k^× ⊆ exp_k(I_k)` (archimedean). This "upper semi-commutativity" holds. "Lower semi-commutativity" (a common core) fails.
- **[D] Effect.** Ind3 is a literal **containment** of unit images in the log-shell packet. It is exactly the first application of `E^S` named in Rem. 3.9.5(v), with `S = I((−)) ⊆ I^Q((−)) = E`. The empty set arises as the intersection with the domain of the iterated logarithm.
  - On volumes, Ind3 gives only "container ≥ image".
  - By (c) and Rem. 3.9.4(iv), Ind3 does not act on the value-group / `q^N` part.

### 3.3 Realified semisimplification (III Rem. 3.9.4)

- **[S] Definition.** `Rss(M) = Fn(M)/(∫f = ∫g)`, a quotient of commutative monoids with an `R_{>0}`-action, with `Rss(M) ≅ R_{≥0}`.
- **[S] Retained:**
  - total measure;
  - additivity on disjoint unions;
  - the `R_{>0}`-action;
  - `Rss(M₁) ⊗ Rss(M₂) ≅ Rss(M₁×M₂)`;
  - the tensor powers `d_α` / `d_A` for `k_{i_A}`, which are independent of `α` in the `Q_{p_v}` form;
  - isomorphisms `Rss(k) ≅ Rss(O_k^×) ≅ Rss(log_k O_k^×) ≅ Rss(k)` compatible with log-volume;
  - archimedean `ρ_k : Rss(O_k^×) ≅ Rss(|k|)`;
  - at bad places, `N ↪ Rss(k) → R ∪ {−∞}` with `1 ↦ −log(q)`, with no interference from the log-link operations up to roots of unity.
- **[S] Forgotten:** regions of equal measure are identified (translates, for example).
- **[D] Consequence.** Rss cannot recover containment or position. Any statement of the form `R_q ⊆ φ(P_B)` must be made **before** passing to Rss or log-volumes. This agrees with (iQ5) and the order (sQ3), (sQ4), then (sQ5).
- **[S] (ii)** shows why a uniform dilation λ ≠ 1 along log-links would leave volumes defined only in `R/Z·log λ`. **[D]** This excludes a vertical dilation. It says nothing about whether the output hull reaches `a`.

### 3.4 Hulls and approximants (III Rem. 3.9.5(i)–(iv))

- **[S]** The hull of a relatively compact `U` is the smallest `λ·O` (all components of λ nonzero) containing `U`; otherwise the hull is `I^Q`. The hull map `φ : P → H` is characterized by (P1)–(P3), and `φ(P) = ⋂_{H ⊇ P} H`.
- **[S]** `Φ(P) = {H ⊆ φ(P) : μ(H) ≥ μ(P)}` and `Ξ(P) = {H ⊆ φ(P) : μ(H) = μ(P)}`. Every hull-approximant indeterminacy is compact (it lies in `φ(P)`).
- **[S] Nonemptiness:**
  - `Φ(P) ∋ φ(P)` always, so `Φ(P) ≠ ∅` unconditionally.
  - `Ξ(P) ≠ ∅` under (Ξ^non 1): every residue degree of `K^cl` over `v_Q` equals 1, **and** `μ(P) = μ(Q)` for some `Z_{p_{v_Q}}`-submodule `Q`.
  - `Ξ(P) ≠ ∅` under (Ξ^arc 1): `v_Q` archimedean.
  - (Ξ2): the **global** analogue is nonempty, because global situations necessarily involve the archimedean place.
  - "In general, it is not so clear whether or not Ξ(P) ≠ ∅."
  - (Ξ3): the inequality `μ(P) < μ(H_{Ξ(P)})` can be strict. **[D]** I checked the example: `μ(H₀ ∪ H₁) = 1 + 1 − μ(Z_p × pZ_p) = 2 − p^{−1}`.
- **[D]** I do **not** assume a local Ξ-witness at bad nonarchimedean places. Nothing below uses Ξ.
- **[D]** In every supplied use, Φ and Ξ approximate a possibility `P`, i.e. a member of the family being hulled. Their nonemptiness never places `R_q` inside `φ(P_B)`.

### 3.5 The `E^S` quotient and formal inverse systems (III Rem. 3.9.5(v), (vi))

- **[S] Definition.** For a proper `S ⊊ E` with `|S| ≥ 2`, `E^S = (E∖S) ⊔ {⋆_S}`.
  - A map between nonempty subsets of `S` induces the identity on `{⋆_S}`.
  - If an empty `S_i` is treated as a formal intersection, i.e. an inverse system of nonempty subsets of `S`, it also maps to `{⋆_S}`.
- **[S] Applications named in the source.**
  - (v): `S = I((−)) ⊆ I^Q((−))`, for upper semi-commutativity.
  - (vi): `S = φ(P)`, identifying `P` with its approximants. The induced relation on `H` is "`H₁ ∼ H₂` iff `H₁, H₂ ⊆ φ(P)`".
  - Bounded families: `S = φ(P_B) = ⋂_{H ⊇ P_β ∀β} H`.
- **[S] (cQ3), p. 141.** The quotient on H corresponds to the "-category" (lc1)/(lc2). Its objects are local-Frobenioid objects equipped with a structure poly-morphism, an `Aut(det^{⊗M}(φ(P_B)))`-orbit of a **linear morphism** to `det^{⊗M}(φ(P_B))`. The local-global version (lc-gl1–3) adds a global object of the global realified Frobenioid, with localization isomorphisms. The formal quotient is "fQ2 modulo fQ1".
- **[D] Formal empty sets versus nonempty hulls.** The literal empty set has empty image, not `{⋆}` (`image_empty_ne_star`). Only an inverse system whose members are nonempty subsets of `S` maps to `{⋆}`. Each hull or approximant is a nonempty actual region.

## 4. Part B: tracing the q-pilot, and the quotient-to-bound principle

### 4.1 Principle, proved from the definition [L]

For `S ⊆ E`, `π = collapseMap S`, and a measure `μ` on `E`:
- **(Q1)** For a literal `H ⊆ E`: `π(H) = {⋆_S}` iff `H ≠ ∅` and `H ⊆ S` (`image_eq_star_iff`).
- **(Q2)** `π(H₁) = π(H₂)` iff `H₁∖S = H₂∖S` and (`H₁` meets `S` iff `H₂` meets `S`) (`image_eq_image_iff`).
- **(Q3)** If `π(H) = {⋆_S}`, then `μ(H) ≤ μ(S)` (`measure_le_of_image_eq_star`).
- **(Q4)** If `F : ι → Set E` with `ι ≠ ∅` and every `π(F_i) = {⋆_S}`, then `⨅_i μ(F_i) ≤ μ(S)`, even if `⋂ F_i = ∅` (`formalSystem_volume_le`). This matches III Rem. 3.9.7 (read last round): the log-volume of a region is an infimum over an inverse system.
- **(Q5)** Arbitrary quotient equality gives no bound. In `Fin 3` with counting measure and `S = {0,1}`, `univ` and `{0,2}` have equal images but volumes 3 > 2 (`image_eq_image_not_bound`).

**[D] What this means for the comparison.** With `S = φ(P_B)` and `vol(S) = B`:
- If the source supplies `π(R_q) = {⋆}` (or the same for a formal system representing the q-pilot), then `a ≤ B` follows after the common normalization (§4.4).
- By (Q1), however, that hypothesis is **equivalent** to `∅ ≠ R_q ⊆ φ(P_B)`. The quotient therefore adds no realization power of its own.
- Equality of `π(R_q)` with the image of some set not contained in `S` gives nothing, by (Q5).

### 4.2 The trace before (sQ5)

Rows T0–T7 are **[S]** apart from the [D] remarks.

| Step | What happens to the q-pilot / its degree |
|---|---|
| T0 (II Def. 4.9(viii)) | The pilot object is determined up to isomorphism by the generators of `O^⊩(−) ≅ N` at bad `w`, together with `{ρ_w}`. It is an object of the global realified Frobenioid `C^⊩` of negative arithmetic degree. Morphisms of F^{⊩×μ}-prime-strips are **isomorphisms** of the data. |
| T1 (III Rem. 3.9.4(iv); Prop. 3.5(ii)(c)) | Through column-1 log-Kummer, the q-pilot's local value-group data `q^N` sits in the coric copy of k and gives `N ↪ Rss(k)`, `1 ↦ −log(q)`. The log-link operations do not interfere with it, up to roots of unity. **[D]** This is the region `R_q` (local components `q_v·O_k` at bad v). With the column normalization it has degree/log-volume `a` (Cor. 3.12(xi-d); Prop. 3.9(iii), read last round). |
| T2 (Cor. 3.12(xii); Rem. 3.9.5(ix)) | The Θ-link is a full poly-isomorphism of F^{⊩×μ}-prime-strips. Its F^⊩ part sends the Θ-pilot at (0,0) to the q-pilot at (1,0). It preserves only isomorphism classes of objects. Locally, objects have non-invertible endomorphisms, hence the `p_v^N` ambiguity; the global FMOD/realified Frobenioids remove it. Its F^{⊢×μ} part transports units only as ×μ-Kummer data, which is exactly the Ism-orbit and lattice data of §3.1. |
| T3 (sQ1, sQ2) | Kummer detachment and Galois evaluation at (0,◦). Unit portions go into the mono-analytic log-shells, compatibly with log-volumes (Prop. 1.2(vi)–(viii)), up to Ind1/Ind2. Ind3 enters as containment in log-shells (§3.2). |
| T4 | Permutation symmetry (0,◦) ≅ (1,◦), as in Fig. 3.8. |
| T5 (sQ3, cQ3) | Hull `φ(P_B)` of the family of possible output regions. Then `det^{⊗M}(φ(P_B))`, an object of the codomain local/global Frobenioids, and the `E^S`-category / local-global collections over it. |
| T6 (sQ4, cQ4) | Log-Kummer in column 1 makes these objects comparable with `1,0F^{⊩×μ}`, up to log-link iterates. |
| T7 (p. 143) | "The chain of poly-isomorphisms of F^{⊩×μ}-prime-strips … forms a closed loop, i.e., up to the introduction of the 'formal quotient indeterminacies'." Only after this does (sQ5) take log-volumes: `B` for the hull, `a` for the q-pilot region (xi-d). |

**[D] Where `a ≤ B` needs input.** Only at T7: some statement placing the q-pilot (T0/T1) in the distinguished class of T5. The source arrows T2–T6 transport the **Θ**-pilot and the units. The objects they produce are the possibilities `P_β`, their hull and its determinant.

The `{⋆}`-membership statements actually established in the supplied text are:
- (α) unit images inside log-shells (Prop. 3.5(ii); Rem. 3.9.5(v));
- (β) `P ⊆ φ(P)`, `P_β ⊆ φ(P_B)`, and approximants `⊆ φ(P)` (Rem. 3.9.5(ii), (vi)).

**No supplied clause states (γ): `R_q ⊆ φ(P_B)`, or that `(q-pilot)^{⊗M}` carries a structure linear morphism to `det^{⊗M}(φ(P_B))`.** If `R_q` were one of the `P_β`, then `a ≤ B` would follow at once from (P2) and (Q3). The content is therefore exactly whether `R_q` belongs to that class.

### 4.3 Frobenioid form; local-to-global sufficiency only

**[D] Lemma (sufficiency).** Assume:
1. a local-global collection over `det^{⊗M}(φ(P_B))` (lc-gl1–3) whose global object is `(q-pilot)^{⊗M}`;
2. at each v, the structure linear morphism `X_v → det^{⊗M}(φ(P_B))_v` gives `deg_v(X_v) ≤ deg_v(det^{⊗M}φ(P_B))` (the orientation under which (lc1) mirrors inclusion `⊆ S`);
3. the global degree is the weighted sum of the localization degrees, with **the same** positive weights on both sides (product formula; Prop. 3.9(iii) normalization).

Then `M·a ≤ M·B`, so `a ≤ B`.

*Proof.* Sum the local inequalities with the common weights, then divide by `M > 0`. ∎

This is sufficiency only. The global target might hold without local morphisms at every v (correction 2).

### 4.4 Normalization and global data

**[S]**
- (xi-d) applies the same `det^{⊗M}` and the same normalized log-volume to both regions.
- (Ob4-3) Tensor-power twists have no substantive effect.
- (xii) A local-only comparison is meaningless, because of the `p_v^N` ambiguity.

**[D]** So the global product formula is needed exactly at §4.3(3), after T7 and before (sQ5). The archimedean place and the labels/capsules (procession normalization) stay inside the global degree. I do not replace the global target by per-place inequalities.

## 5. Part C: the unresolved implication

**Faithful hypotheses H:**
- Thm 3.11(i)–(iii), with Ind1, Ind2 as in II Ex. 1.8(iv) / Def. 4.9 and III Prop. 1.2(vi)–(viii), and Ind3 as in III Prop. 3.5(ii);
- the IPL composite of III Rem. 3.10.2 / 3.11.1(iii) (read last round);
- III Rem. 3.9.4 and 3.9.5(i)–(ix), including (cQ3) and the closed loop on p. 143;
- II Def. 4.9(viii) (pilot object, isomorphism-only morphisms);
- Prop. 3.9(iii) and the global product formula.

**Unresolved implication (UI):**
> H ⟹ the M-th tensor power of the q-pilot object at (1,0), after column-1 log-Kummer (sQ4), underlies a local-global collection over `det^{⊗M}(φ(P_B))` in the sense of (lc-gl1–3).
>
> In region terms: `R_q`, or a formal inverse system representing it, satisfies `π_{φ(P_B)}(R_q) = {⋆}`, up to the volume-preserving indeterminacies (Ind1, Ind2 [L], tensor-power twists, log-iterates).

The conclusion of (UI) implies `a ≤ B`, by (Q3)/(Q4) or by §4.3. It is a **structural** statement, stronger than the target, not the target renamed. The global-degree-only version, `deg((q-pilot)^{⊗M}) ≤ deg(det^{⊗M}φ(P_B))`, *would* be the target, and I do not offer it as a premise.

**Which source arrow fails to provide it: the closed-loop sentence (III p. 143, T7).** It has two readings.
- **(R1)** The loop closes as a chain of poly-isomorphisms of F^{⊩×μ}-prime-strips, with endpoints comparable after formal quotients. By Def. 4.9(viii), F^{⊩×μ}-morphisms are isomorphisms of data. By (Q2), the `E^S` quotient keeps everything outside S distinct. So under R1 the loop identifies the q-pilot with the distinguished class only if (γ) already holds. Under R1 I cannot derive (UI).
- **(R2)** "Closed up to formal quotient indeterminacies" means that the q-pilot's class in "fQ2 modulo fQ1" is the distinguished class of `det^{⊗M}(φ(P_B))`. Under R2, (UI) is the source's statement, and `a ≤ B` follows by §4.1 and §4.3.

The supplied text does not settle which reading is meant. I flag this as the **decisive ambiguity** and do not guess.

**Status.** This is an **inability to complete the derivation from the supplied text**, not a proved obstruction. No supplied clause contradicts R2, and nothing here shows that the source's hypotheses are insufficient (correction 5).

## 6. Optional kernel: `RequestProject/IndeterminacyQuotientCriticalComparison.lean`

It checks the two inferences that §3.1 and §4.1 depend on:
- the literal `E^S` definition, with (Q1)–(Q5);
- Ism-type lattice preservation implies Haar modulus 1, and orbit unions are bounded above.

It does not formalize IUT objects. The Ism hypothesis (an automorphism preserving a nonempty compact open lattice) is the lattice clause of II Ex. 1.8(iv), read on the `Q_p`-space of H-invariants. That this lattice is compact open there is cited (AbsTopIII), not proved.

- **Imports:** `public import Mathlib`. **Namespace:** `IndeterminacyQuotientCriticalComparison`.
- **Build:** `lake build RequestProject.IndeterminacyQuotientCriticalComparison` → `Build completed successfully`. Only this module and its Mathlib dependencies were built for verification. No unrelated historical files were modified or re-exported.
- **SHA256:** `c961a6fedb8c834fdd6849b5b7e3903680c466884b0b34651df95bd03f6e5b73`.
- **`#print axioms`:** each of `image_eq_star_iff`, `image_eq_image_iff`, `image_empty_ne_star`, `measure_le_of_image_eq_star`, `formalSystem_volume_le`, `image_eq_image_not_bound`, `addEquivAddHaarChar_eq_one_of_preserves`, `measure_image_eq_of_preserves` and `measure_orbit_union_le` depends only on `[propext, Classical.choice, Quot.sound]`.
- No `sorry`, `admit`, new axioms or unsafe code.

## 7. Smallest next step

Read verbatim two passages:
1. the (Ob5)/(Ob6) displays of III Rem. 3.9.5(vii), which say which objects are the members collapsed to `⋆` over `φ(P_B)` and `det^{⊗M}(φ(P_B))`;
2. the final displays of [FrdII] Example 5.6(iii), (iv), cited for (lc-gl).

Then decide one question: **does the pilot object of the (sQ4)-adjusted codomain strip `1,0F^{⊩×μ}` count as an object of the local-global `E^S`-collection category over `det^{⊗M}(φ(P_B))`?** That is, R2 versus R1 at T7.
- If yes, (UI) holds and `a ≤ B` follows from the proved §4.1 / §4.3.
- If those passages make the members only the Θ-possibilities, then (UI) must come from some other source clause, and that clause would be the next object to read.
