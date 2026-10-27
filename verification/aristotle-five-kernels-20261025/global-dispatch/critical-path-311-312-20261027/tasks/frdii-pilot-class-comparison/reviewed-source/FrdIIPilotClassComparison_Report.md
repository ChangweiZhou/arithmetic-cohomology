# FrdII Example 5.6(iii)–(iv) and the q-pilot distinguished-class question (Corollary 3.12, (xi-e) → (xi-f))

**Toolchain.** Lean 4.28.0, Mathlib commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. This is not your pinned 4.32. This round produced **no Lean file**. None of the inferences below is a new indispensable structural step that a source-bound kernel could check without first formalizing Frobenioids (see §5). No build was run, and no historical artifact was changed or re-exported.

**Tags used throughout.**
- **[S]** A fact from the supplied text: the IUTIII excerpts (Sources 1–3) or the FrdII digest.
- **[C]** A fact from a cited definition that was not supplied. It is used as an input and named explicitly.
- **[D]** A mathematical argument I supply.
- **[H]** A hypothesis that is not instantiated from the source.

**Bottom line (details in §3).**
- **Numerical target `−|log q| ≤ −|log Θ|`:** NOT YET DETERMINED by my derivation.
- **The structural route itself** ("the adjusted q-pilot tensor power is an object of the restricted local-global collection over `D = det^{⊗M}(φ(P_B))`") does not, in my derivation, add any information beyond the target. I find three possible readings of what "membership" means:
  - **(A)** Read literally, (lc-gl1)–(lc-gl3) can be satisfied by the q-pilot at the nonarchimedean places, but carry no numerical content there (§2.3).
  - **(B)** If one also requires a global structure arrow, membership becomes **equivalent** to the target, so it cannot be used as an input.
  - **(C)** If structure morphisms must be the rigidified region inclusions, membership is **strictly stronger** than the target, and no supplied clause asserts it.
- The FrdII functors and the closed loop before (sQ5) do not decide (B) or (C) (§2.5).
- This is a limitation of my derivation from the supplied text. It is not a proof that the published argument is logically insufficient: I have not built a model that satisfies all the source properties while the inequality fails.

---

## (i) How the FrdII functors correspond to (lc-gl1)–(lc-gl3) and (fQ1)/(fQ2)

### 1.1 What the source says

- **[S] FrdII Ex. 5.6(iii)–(iv), from the digest.**
  - There are functors `L_v : C_g → (U_v)^top` and `J_v : C_v → U_v`.
  - `L_v` is GC-admissible and 1-compatible with `D_g → D_v^top`.
  - `J_v` is LC-unit-admissible.
  - `Π_v ↠ G_v` lies above `Π_g ↠ G_g`, and `G_v ↠ Decomp_v ⊆ G_g`.
  - The monoid types satisfy `Λ̲_v ≥ Λ_g` and `Λ̲_v ≥ Λ_v`.
  - At nonarchimedean places, `Φ_v ⊆ Φ̲_v` and `Φ̲_v^birat = Φ_v^birat + Φ_v^cnst`, where `Φ_v^cnst` is group-like and sends every arrow to an isomorphism.
  - `^top` is "the displayed source operation". The digest explicitly does not assert that it is realification.
- **[S] III p. 141, (lc1)/(lc2).** These define the "E^S-category" at `v`:
  - objects are local-Frobenioid objects `X` with a structure poly-morphism, namely an `Aut(D_v)`-orbit of a **linear** morphism `X → D_v` (FrdI Def. 1.2(i));
  - morphisms are those compatible with the structure poly-morphisms.
- **[S] III p. 142, (lc-gl1)–(lc-gl3).** An object of the local-global collection consists of three pieces of data:
  - a local E^S-object at each `v ∈ V`;
  - a global object in the **global realified** Frobenioid of the F^{⊩×μ}-prime-strip;
  - localization isomorphisms between (the image of the local object in the *realification of the local Frobenioid*) and (the localization of the global object at the element of `Prime(−)` corresponding to `v`).

  (fQ1) is this category. (fQ2) is the same with the original local Frobenioid in place of the E^S-category. The formal quotient is "fQ2 modulo fQ1".
- **[S] Relation to FrdII.** The source calls the FrdII functors "closely related". It does not say they are identical.

### 1.2 The dictionary I use

The matching below is **[D]**, except where an entry is marked **[H-corr]**.

| (lc-gl) datum | FrdII datum | Remark |
|---|---|---|
| global realified Frobenioid of `1,0F^{⊩×μ}` (lc-gl2) | `C_g` | `Λ̲_v ≥ Λ_g` allows global realified data to localize. |
| local Frobenioid at `v` (underlies lc-gl1 and fQ2) | `C_v` | `Λ̲_v ≥ Λ_v`. |
| "realification of the local Frobenioid", where (lc-gl3) compares | `(U_v)^top`, the codomain of `L_v` | **[H-corr]**: this is what (lc-gl3)'s wording requires of `L_v`'s codomain. |
| image of the local object in that comparison category | `J_v(X)` followed by the passage `U_v → (U_v)^top` | **[H-corr]**: I assume a canonical functor `U_v → (U_v)^top`. The digest does not display one. |
| localization at `Prime(−) ∋ v` | `L_v`, together with `G_v ↠ Decomp_v ⊆ G_g` and `D_g → D_v^top` | `v` corresponds to a decomposition class in `G_g`. |
| structure arrow to `D_v` (lc1) | **none** | FrdII supplies no structure arrow to a hull object. The E^S restriction is extra IUTIII data. |

**Which operation is realification.** Only (lc-gl2) and (lc-gl3) name realification. I do **not** identify `^top` with realification. Where the argument needs order or isomorphism facts in the comparison category, I state them as **[C]/[H]** about "the realification of the local Frobenioid" in the sense used by (lc-gl3), meaning the realification construction of [FrdI]. I have not verified its exact definition number, and it was not supplied.

**[D] Consequence.** FrdII supplies the **ambient** functors that (fQ2) needs. Every FrdII statement in the digest (admissibility, compatibility with bases and groups, the monoid-type inequalities, the decomposition of `Φ̲_v`) is uniform over objects. None of them singles out an object. So FrdII alone cannot prove that a *specific* object lies in fQ1 rather than only in fQ2. Any object-specific content has to come from (lc1).

---

## (ii) Localizing the q-pilot explicitly and testing for structure morphisms

Notation:
- `G := (q-pilot)^{⊗M}` is the M-th tensor power of the q-pilot object at (1,0). It lives in the global realified Frobenioid `C_g` of `1,0F^{⊩×μ}`, after the column-1 log-Kummer adjustment (sQ4).
- `D^{gl}` and `D_v` are the global and local incarnations of `det^{⊗M}(φ(P_B))`. Their existence is stated in (cQ3) [S]: "local and [by allowing v to vary] global Frobenioids".

### 2.1 Step 0: the pilot object and its rigidification

- **[C]** II Def. 4.9(viii), as recalled last round and not re-read here: the pilot object is determined up to isomorphism by the generators of `O^⊩ ≅ N` at the bad places, together with the localization data `{ρ_v}`. Morphisms of F^{⊩×μ}-prime-strips are isomorphisms of the data.
- **[S]** (xi-d): the q-pilot is defined "at the level of realifications of Frobenioids of [global] arithmetic line bundles".
- **[D]** The **rigidification** of the pilot is therefore its realified divisor data at the bad places, read through `ρ_v`. This datum fixes *which* line bundle is meant, not just its isomorphism class.

### 2.2 Step 1: the localizations `L_v(G)`

**[D]** `L_v(G)` is an object of `(U_v)^top`. Its divisor data at `v` is `M` times the pilot's local datum:
- at bad `v`, `M` times the `q`-generator datum;
- away from the bad places, the pilot's local datum as given by Def. 4.9(viii) [C].

The comparison in (lc-gl3) requires a local object `X_v ∈ C_v` whose image is isomorphic to `L_v(G)`.
- **[D]** At bad `v`, `X_v` can be taken to be the local object attached to `M` times the integral `q`-generator. It lies in `C_v`, since `Φ_v ⊆ Φ̲_v` and `J_v` is LC-unit-admissible.
- **[H]** At the remaining places, and in the presence of the group-like constant part `Φ_v^cnst ⊆ Φ̲_v`, I assume that `L_v(G)` lies in the essential image of the comparison composite. The digest does not decide this.

**[D, tentative]** Group-like divisors that send arrows to isomorphisms are exactly what let global objects of arbitrary signed degree localize. This points in the direction of §2.3: degree information is not kept at the level of local isomorphism classes.

### 2.3 Step 2: the structure linear morphism of (lc1)

**[S], III Cor. 3.12(xii).** Objects of the local Frobenioids "admit endomorphisms which are not automorphisms". Working only locally, one cannot tell whether a local object "corresponds to a given open submodule of the log-shell at v or to … the `p_v^N`-multiple of this submodule". So, for `v ∈ V^non`, the object attached to a region `U` and the object attached to `p_v^N·U` are **isomorphic** in the local Frobenioid. This is exactly why the Θ-link, which preserves only isomorphism classes, leaves the `p_v^N` ambiguity open.

**[D] Lemma 1 (local inertness at nonarchimedean places).** Let `v ∈ V^non`. Let `X_v` be attached to a compact open region `U`, and let `D_v` be attached to the hull region `W = φ(P_B)_v` (via `det^{⊗M}`). Then `X_v` admits a linear morphism to `D_v`.

*Proof.* Two inputs are needed:
- `U` is compact and `W` is open with nonempty interior, so `p_v^N U ⊆ W` for some `N ≥ 0`.
- **[C]** The inclusion `p_v^N U ⊆ W` gives a linear morphism (Frobenius degree 1, FrdI Def. 1.2(i)) from the object of `p_v^N U` to the object of `W`. This is the standard model-Frobenioid dictionary in which inclusions of `O`-stable lattice-type regions give linear morphisms.

Composing with the [S]-isomorphism `X_v ≅ object(p_v^N U)` gives a linear morphism `X_v → D_v`. Its `Aut(D_v)`-orbit is a structure poly-morphism. ∎

**[D] What Lemma 1 means.** The **existence** of an (lc1) structure poly-morphism places no constraint on `X_v`, whichever region `U` it comes from. In particular it holds for the lift of `L_v(G)` from §2.2, whatever the relative sizes of the q-pilot and the hull. Any numerical content would have to sit in **which** linear morphism is chosen: in its divisor `Div(α_v) ∈ Φ_v`, whose degree can be raised arbitrarily by composing with non-invertible endomorphisms of `D_v`. The `Aut(D_v)`-orbit in (lc1) removes only the *automorphism* ambiguity, not this *endomorphism* ambiguity.

**Archimedean places.** (xii) is stated for `v ∈ V^non`. I do **not** extend Lemma 1 to `V^arc`. **[H-arc]**: whether a linear morphism to `D_v` exists for every relevant archimedean local object is not decided here.

### 2.4 Step 3: the localization isomorphisms of (lc-gl3)

**[D]** Fix the lift `X_v` from §2.2. (lc-gl3) asks for an isomorphism between the image of `X_v` and `L_v(G)`. This holds by the choice of `X_v` at bad `v`, and under [H] elsewhere. As stated, (lc-gl3) involves only `X_v` and `G`. It does **not** involve `α_v` or `D^{gl}`, and no clause of (lc-gl1)–(lc-gl3) links `Div(α_v)` to the global object.

So, at the nonarchimedean places, the literal data (lc-gl1)–(lc-gl3) for `G` exist under the hypotheses [H] and [H-corr] above. At the archimedean places, existence additionally depends on [H-arc].

### 2.5 Step 4: the Kummer/evaluation composite and the closed loop before (sQ5)

- **[S]** (p. 143): the chain runs
  - from the q-pilot strip,
  - through the Θ×μ_LGP-link,
  - through the poly-isomorphisms induced by (sQ1) and (sQ2),
  - through (sQ3) and (sQ4).

  This chain of poly-isomorphisms of F^{⊩×μ}-prime-strips "forms a closed loop, i.e., up to the introduction of the 'formal quotient indeterminacies'".
- **[S]** (xii) and Rem. 3.6.2(i): the link preserves only isomorphism classes of objects.
- **[D]** Every arrow in the chain is a (poly-)isomorphism. Isomorphisms carry existing morphisms to existing morphisms and preserve every isomorphism-invariant property. They cannot create a non-invertible morphism that did not already exist. Specifically:
  - Under reading (A), membership of `G` is already available (§2.3–2.4, under [H], [H-corr] and [H-arc]). The loop neither supplies nor obstructs it.
  - The existence of a **global** linear morphism `G → D^{gl}` is an isomorphism-invariant property of the pair. The loop transports it if it exists but does not produce it.
  - The *position* of the q-pilot region relative to `φ(P_B)` inside the ambient `1,◦U^Q` is known only up to the indeterminacies Ind1–Ind3 and the formal quotients. No arrow of the chain maps the q-pilot region into the family `{P_β}`.
- **[D] The first source arrow that does not supply what is needed.** Under readings (B) and (C), the first such arrow is the (lc1) clause itself. It requires *a* linear morphism, which always exists (Lemma 1). It does not require the morphism to be compatible with a global structure arrow (B) or with the Kummer-rigidified region embedding (C). The closed-loop sentence is the only remaining candidate. It speaks of closure "up to formal quotient indeterminacies", not of the q-pilot's membership in a *constrained* class. The previous round's R2 reading has to be made precise as (B) or (C) below before it says anything.

---

## (iii) Result: three precise readings of "membership" and what each gives

### 3.1 Reading (A): (lc1)–(lc-gl3) as literally stated

**[D] Proposition A.** At the nonarchimedean places, the q-pilot tensor power `G` underlies an object of (fQ1) over `D` under the hypotheses [H] and [H-corr]. For the full (fQ1) object, the archimedean places additionally need [H-arc]. Under (A), membership implies **no** inequality between `deg G` and `deg D^{gl}`.

**[D] Proof sketch.** Existence follows from §2.2–2.4 (Lemma 1 and the free choice of `α_v`). For the second claim, the same membership argument goes through after replacing `G` by an object of larger degree whose localizations are lifts of the same kind. Such an object exists because the global degree is varied by changing the realified divisor at a bad place, and Lemma 1 is insensitive to this. So membership holds on both sides of any proposed bound.

This is the Frobenioid-level failure of the region-level principle (Q3) from last round. At region level, members of the E^S class are *literal subsets of S* with a fixed position in `E = I^Q`. The Frobenioid object in (lc1) remembers position only up to `p_v^N` [S, (xii)]. (cQ3) says the region quotient "may be understood as corresponding to" the E^S-category. That is an analogy, not an equivalence that preserves (Q3).

### 3.2 Reading (B): add a global structure arrow

Suppose (fQ1) additionally requires a global linear morphism `γ : G → D^{gl}` in the realified global Frobenioid, with `α_v` (under the isomorphisms `ι_v`) equal to the localization of `γ` at `v`.

**[D] Proposition B.** Assume:
- **[C]** In the global realified Frobenioid, a linear morphism `A → B` exists iff `deg B − deg A ≥ 0`, and the divisor of such a morphism is any `(δ_v) ∈ ⊕_v R_{≥0}` with `Σ_v w_v δ_v = deg B − deg A`. Here `w_v > 0` are the product-formula weights, with the same normalization on both sides (Prop. 3.9(iii); (xi-d)).
- The local lifts of §2.2 exist.

Then membership under (B) is **equivalent** to `deg(G) ≤ deg(D^{gl})`. After the common normalization of (xi-d), dividing by `M > 0` turns this into `−|log q| ≤ −|log Θ|`.

*Proof.* (⇒) The degree of `Div(γ)` is a nonnegative weighted sum, which equals `deg D^{gl} − deg G`. (⇐) Pick any nonnegative distribution `(δ_v)` with the required weighted sum, let `γ` be the linear morphism with that divisor, and set `α_v := ι_v ∘ L_v(γ)`, using Lemma 1 freedom at the nonarchimedean places. ∎

**Consequence.** Reading (B) is the target restated, so it **cannot be supplied as an input** (per your corrections). Per-place domination is *not* needed under (B): the divisor of `γ` may be distributed freely over the places. This corrects the per-place orientation assumption §4.3(2) of the previous report, which is unnecessary on this reading.

### 3.3 Reading (C): rigidified region inclusions

Suppose (fQ1) instead requires each `α_v` to be the linear morphism induced by a literal inclusion `R_{q,v} ⊆ φ(P_B)_v` in the Kummer-rigidified ambient `1,◦U^Q_v`, up to the volume-preserving indeterminacies Ind1, Ind2, the tensor twists and the log-iterates.

**[D] Proposition C.** Under (C), membership implies the target. Sum the local volume inequalities with the common weights (last round's §4.3). However, membership under (C) is **strictly stronger** than the target: it requires per-place containment, including at every bad place and at the archimedean place. No supplied clause asserts per-place containment `R_{q,v} ⊆ φ(P_B)_v`.

The local volumes needed to test per-place containment at the bad places are the explicit Θ-pilot and log-shell volumes. They were not supplied, so I do not evaluate them. A failure of (C) at one place would refute only this route, not the target (correction 2).

### 3.4 Answer to deliverable item 3

**Status: NOT YET DETERMINED** for the numerical target.

**[D] Established, under the hypotheses listed in each proposition.**
- The FrdII functors provide only the ambient (fQ2) structure.
- Restricted membership is inert under (A), target-equivalent under (B), and stronger than the target but unsupplied under (C).
- The closed loop consists of isomorphisms, so it can decide none of these.

**[D] So the "remaining sufficient route" named in your request does not, in my derivation, give a non-circular sufficient route.**
- Under (A) it is not sufficient.
- Under (B) it is circular.
- Under (C) it needs an unsupplied per-place containment.

**Residual independent implication (RI).**

> From Theorem 3.11 (with Ind1–Ind3), the IPL composite and the closed loop of III p. 143, conclude that the realified log-volume `−|log q|` of the input q-pilot equals the log-volume of some member of the family of possible output data whose hull is `φ(P_B)`, or of a formal system of such members. In other words, (xi-f)'s clause holds in the strong form: "this construction of output data possibilities constitutes … a construction … of the pilot-object log-volume of the input data".

- Given (RI), the inequality follows from the proved (Q3)/(Q4), or from (P2) together with monotonicity.
- (RI) is not the target renamed: it asserts that a specific value is realized, not a bound.
- Localization does not give (RI). The FrdII functors are object-uniform (§1.2). Lemma 1 makes (lc1) existence automatic at the nonarchimedean places.
- The supplied quotient construction does not give (RI) either. The E^S quotient identifies members of `S` but never adds members (Q1, Q2). "Linked/related via isomorphisms of F^{⊩}-prime-strips" in (xi-d)/(xi-e) is a relation between prime-strips, and isomorphisms preserve only isomorphism classes [S, (xii)].
- I cannot derive (RI) from the supplied text. That is a limitation of my derivation. I have not shown that the published theorem's hypotheses fail to imply it, and I do not claim that they fail.

**If YES were obtained**, the derivation of the normalized inequality would be:
1. (RI) or (B).
2. Prop. 3.9(iii): global degree equals log-volume.
3. The same `det^{⊗M}` normalization on both regions (xi-d), so `M` cancels.
4. The product formula with common weights, including the archimedean place, all labels `j ∈ |F_l|` and the capsule normalization.
5. The conclusion `−|log q| ≤ −|log Θ|` (xi-f).

Membership is **not** claimed to be necessary for the target.

---

## (iv) Read and assumption ledger

**Read this round.** Sources 1–3 exactly as supplied (III Rem. 3.9.5(vii) Ob5–Ob6; (ix) pp. 141–144; Cor. 3.12(xi-d)–(xii) pp. 183–186), and the FrdII digest.
- I have **not** read the FrdII paper itself, only your digest.
- I have not read FrdI Def. 1.2/1.3, the realification construction, or II Def. 4.9(viii) this round.
- I do not claim that the full papers or all subsidiary definitions were supplied or read.

| Tag | Item | Where it is used |
|---|---|---|
| [S] | (lc1)/(lc2), (lc-gl1)–(lc-gl3), (fQ1)/(fQ2) (III pp. 141–142) | §1 |
| [S] | Local `p_v^N` ambiguity; non-invertible endomorphisms (III Cor. 3.12(xii)) | Lemma 1 |
| [S] | Closed loop of poly-isomorphisms (III p. 143); link preserves only isomorphism classes ((xii)) | §2.5 |
| [S] | FrdII functors `L_v`, `J_v`; admissibility; `Φ_v ⊆ Φ̲_v`; `Φ^cnst` | §1.2, §2.2 |
| [C] | Linear morphism means Frobenius degree 1 (FrdI Def. 1.2(i), cited in the source, not supplied) | Lemma 1, Prop. B |
| [C] | Inclusions of `O`-stable regions give linear morphisms (model-Frobenioid dictionary; not supplied) | Lemma 1 |
| [C] | Global realified Frobenioid: degree, divisors in `⊕ R_{≥0}`, product-formula weights (Prop. 3.9(iii)) | Prop. B |
| [C] | Pilot object datum (II Def. 4.9(viii), recalled from last round) | §2.1–2.2 |
| [H-corr] | `(U_v)^top` plays the role of (lc-gl3)'s "realification of the local Frobenioid"; there is a canonical functor `U_v → (U_v)^top` | §1.2, §2.4 |
| [H] | `L_v(G)` lies in the essential image of the local comparison functor away from the bad places | §2.2 |
| [H-arc] | Archimedean analogue of Lemma 1, not established | §2.3 |
| — | Not assumed: the target, any per-place inequality, (RI), R2, a new fullness/conservativity/order-reflection property, `^top` = realification | — |

**Earlier corrections, all respected.**
- Fixed `B` may have several exact-volume witnesses; nothing here uses an impossibility claim.
- No local failure is treated as a global obstruction (Prop. C).
- Neither DOM nor `B − t ≥ a − t` is used.
- `formalSystem_volume_le` is used only as an infimum inequality after (RI).
- No Ism or Haar lemma is used.
- Quotient equality, isomorphism of strips and distinguished-class membership are kept distinct.

## 5. Lean

No Lean was written this round, so no build, hash or `#print axioms` is reported.
- Lemma 1 and Props. A–C depend on the Frobenioid facts marked [C]. Formalizing those would mean reconstructing Frobenioid theory, which is outside this round's scope.
- The only parts that could be checked without that theory are the "choose `N` with `p^N U ⊆ W`" step and the nonnegative-distribution step of Prop. B. These are generic real/order facts, i.e. the kind of new generic library you asked me not to add.

The previous kernel `RequestProject/IndeterminacyQuotientCriticalComparison.lean` is unchanged and was not recompiled.
