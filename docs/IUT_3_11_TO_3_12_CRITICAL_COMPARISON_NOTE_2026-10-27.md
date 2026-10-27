# On the passage from Theorem 3.11 to Corollary 3.12 of IUT III: an assessment of the formal and source-level comparison

*Note, 27 October 2026. Prepared with Claude Code at the request of the project owner.*

**Snapshot.** All repository references are to branch `codex/iut-consolidated-20261020` at
commit `b4cf69a2` unless stated otherwise. The Aristotle returns discussed in §4 are preserved
at commit `f128f964` under
`verification/aristotle-five-kernels-20261025/global-dispatch/critical-path-311-312-20261027/`.
No Lean code was written, built or modified for this note.

**Labels.** Every claim in this note carries one of four labels:
- **[L]** a Lean declaration in the repository (toolchain `leanprover/lean4:v4.32.0`). The cited
  files contain no `sorry` and no `axiom` declaration. They were not rebuilt for this note.
- **[A]** a result returned by Aristotle under Lean 4.28 / Mathlib `v4.28.0`. It has not been
  checked under the pinned 4.32 toolchain.
- **[S]** a reading of IUT III or II, based on the excerpts supplied to Aristotle and recorded in
  its reports. It does not rest on an independent reading of the full papers.
- **[D]** an argument given in this note.

---

## Abstract

We review the current state of the project's attempt to establish, in a source-faithful
manner, the implication from Theorem 3.11 to Corollary 3.12 of Mochizuki's *Inter-universal
Teichmüller Theory III*. The focus is on Step (xi-e) → (xi-f) of the proof of Corollary 3.12,
which is the locus of the objection of Scholze and Stix.

The note makes six points:
1. The repository already contains Lean-checked results that settle the question *relative to
   its formalisation of Theorem 3.11*:
   - Step (xi) is independent of the formalised content of Theorem 3.11;
   - over that content, Step (xi) is equivalent to an inequality of Szpiro strength;
   - this remains so when the copies of the arithmetic holomorphic structures are kept distinct
     and the transports between them are not ring isomorphisms.
2. Four rounds of remote source analysis carried out on 27 October 2026 have independently
   arrived at the same localisation. They could not terminate, for reasons that we make
   explicit.
3. Among the simplifications in the repository's model, exactly one bears on Step (xi): the
   output volume law of the multiradial algorithm. We formulate the lemma that would settle it.
4. The most recent proposed strategy (commit `b4cf69a2`) closes a commutative diagram of global
   realified Frobenioids. We prove that the missing arrow of that diagram exists only in the
   vacuous range $B \ge 0$. Without the natural identification of hull degrees, the diagram is
   equivalent to the target inequality.
5. None of this constitutes a refutation of Corollary 3.12, or a proof that the published
   argument is circular. We state precisely what is and is not established.
6. We close with recommendations for the critical path.

---

## 1. Introduction

### 1.1 The question

Corollary 3.12 of [IUT-III] asserts the inequality
$$-|\log(\underline{\underline{q}})| \;\le\; -|\log(\underline{\underline{\Theta}})|,$$
in which the right-hand side is the procession-normalised log-volume of the holomorphic hull of
the union of the possible images of a $\Theta$-pilot object. Here "possible images" means images
subject to the indeterminacies (Ind1)–(Ind3) of Theorem 3.11. The inequality is the input from
which [IUT-IV] derives Szpiro-type and abc-type bounds.

The proof passes from the multiradial representation of Theorem 3.11 to the inequality in
Step (xi).

Scholze and Stix [SS] argue as follows: once the various copies of the real numbers and of the
arithmetic holomorphic structures are identified compatibly, the argument yields only a trivial
inequality, and nothing in the paper justifies the required non-trivial one. Mochizuki [Mo18]
replies that such identifications are not permissible, and that the inequality follows once the
distinct copies are retained.

The disagreement is therefore about whether a certain simplification is legitimate, rather than
about a computation.

### 1.2 The project's question

On 27 October 2026 the project owner restricted work to the critical path:
- earlier results of the IUT papers enter as explicit mathematical inputs, and their proofs are
  not reconstructed;
- the task is to decide whether Corollary 3.12 follows from Theorem 3.11 together with the
  earlier results that the proof cites.

The question addressed here is: *with the critical path formalised and no identification of
copies imposed, can Step (xi-e) → (xi-f) be derived?*

### 1.3 Summary of conclusions

1. Relative to the repository's formalisation, the answer is negative, and this is Lean-checked
   (§3). Keeping the copies distinct does not change the answer, provided the volume
   compatibilities that [IUT-III] itself asserts (Prop. 3.9) hold (§3.3).
2. The formalisation is faithful to the source in all respects relevant to Step (xi) except one:
   the per-output volume law of the multiradial algorithm, which the model posits rather than
   derives (§5). We expect this law to follow from the *statement* of Theorem 3.11(i), and we
   identify the lemma to be proved.
3. The latest proposed proof strategy is obstructed (§6, Proposition 6.2).
4. "Not derivable from the statement of Theorem 3.11" is distinct both from "Corollary 3.12 is
   false" and from "the published argument is circular" (§7).

---

## 2. Setting and notation

Fix initial $\Theta$-data $D$ with prime $\ell \ge 5$ and $\ell^* = (\ell-1)/2$. Write:

- $a := -|\log(\underline{\underline{q}})| < 0$ for the normalised log-volume, equivalently the
  normalised degree, of the $q$-pilot.
- $s > 1$ for the procession-normalised average of the theta exponents $j^2$, $1 \le j \le \ell^*$.
  The $\Theta$-pilot has normalised degree $s \cdot a$ in its own column
  ([L] `ThetaLink.pilot_degrees`, `degTheta_pilot_gauStrip`).
- $B := -|\log(\underline{\underline{\Theta}})| \in \mathbb{R} \cup \{+\infty\}$.
- $V$ for the log-volume of the holomorphic hull of the log-shell container,
  $\mathrm{hull}(\mathrm{VC}(I))$.
- $t$ for the log-volume of the actual (un-indeterminate) image of the $\Theta$-pilot, and
  $\delta = B - t$ for the enlargement produced by (Ind1)–(Ind3) and the hull.

**Corollary 3.12** is the inequality $a \le B$.

**Step (xi).** In the repository, Step (xi) is formalised as `LogLink.XiPrinciple`. It asserts
that some output of the multiradial algorithm, transported along a $\Theta$-link, has the
log-volume of the $q$-pilot region of the target.

**The output law.** Suppose every output has the form $\mathrm{LGP}\cdot S$ with
$S \subseteq \mathrm{hull}(\mathrm{VC}(I))$ and
$$\operatorname{vol}(\mathrm{LGP}\cdot S) \;=\; s\cdot a + \operatorname{vol}(S).$$
The repository calls this the *ThetaShift law*. Under it, Step (xi) is equivalent to
$$(s-1)\,|\log q| \;\le\; V, \tag{SS}$$
which the repository calls the Scholze–Stix inequality ([L] `Wall.SSIneq`).

**Strength of (SS).** The repository's local formulas bound $V$ in terms of the ramification of
$K$, never in terms of $\operatorname{ord}_v(q)$ (audit in `Iut/WallEquiv/README.md`). An
inequality bounding $|\log q|$ by such a quantity is of Szpiro strength. Indeed, (SS) for all
initial $\Theta$-data implies the abc conjecture in the repository's formulation
([L] `WallEquiv.NonDerivable.classicalABC_of_forall_xi`).

---

## 3. Formal results available in the repository

### 3.1 The conditional chain

- **Theorem 3.11 holds in the model:** `thm311_model` (`Iut/LogLink/Thm311.lean:190`) proves
  `Thm311 L K` for every log-theta-lattice `L` and every unit-induced Kummer data `K`. [L]
- **Theorem 3.11 and Step (xi) give the Corollary 3.12 variant:** `variant_of_thm311`
  (`Thm311.lean:214`). [L]
- **The chain continues to the abc conjecture:** `classicalABC_of_thm311`. [L]

The variant is explicitly *not* identified with the published Corollary 3.12
(`Iut/Cor312/Statement.lean`).

### 3.2 Non-derivability

`Iut/WallEquiv/NonDerivable.lean` collects into `Thm311Package` everything the repository proves
at the level of Theorem 3.11, with the arithmetic decoupled. It proves:

- **Faithfulness:** `xi_ofThetaData_iff`. For genuine data, the package's Step (xi) is the
  lattice's `XiPrinciple`. [L]
- **Sharp form:** `Thm311Package.xi_iff` (line 273). Over every package, Step (xi) is equivalent
  to $(s-1)a \le V$. [L]
- **Independence:**
  - `family` (line 408) realises every $\ell$, every $\log q > 0$, and every $V, R$ subject only
    to $V - s\cdot a \le R$;
  - `not_forall_xi` (line 543) shows that Step (xi) fails in some package;
  - `exists_package_xi` (line 498) shows that it holds in another. [L]

Thus, relative to the formalised content of Theorem 3.11, Step (xi) is *independent*: neither it
nor its negation is a consequence. This is the analogue of the independence of a postulate from
an axiom system. It says nothing, by itself, about the truth of (SS) for genuine data.

### 3.3 Without identification of copies

The multi-container model (`Iut/Wall/MultiContainer.lean`) is designed to *avoid* the
identifications of [SS]:
- each Hodge theater has its own container, its own log-volume and its own $q$-pilot region;
- transports between distinct theaters are mono-analytic but, in general, not ring isomorphisms
  ([L] `alt_alien_horiz`, `alt_alien_vert`, `negModel`).

Within this model:

- **Reduction theorem** ([L] `wallOn_iff_of_thetaShift`, `MultiContainer.lean:341`). Under the
  ThetaShift law, the wall along a relation $L$ is equivalent to
  $$\forall\, (h_1,h_2)\in L:\quad (s-1)|\log q| - \operatorname{dist}(h_1,h_2) \;\le\; V,$$
  where $\operatorname{dist}$ is the log-volume distortion of the transport. Step (xi) thus
  depends on the transports *only* through their volume distortion.
- **Volume compatibility forces (SS)** ([L] `wallOn_iff_ss_of_volCompat`). If every transport
  preserves log-volume, the wall is (SS), whether or not the transports are ring isomorphisms.
  This compatibility is asserted by [IUT-III], Prop. 3.9(ii),(iv) and Theorem 3.11(ii).
- **Distortion is excluded.**
  - [L] `chainModel D k` realises a distortion of $k|\log q|$ per $\Theta$-link. Its wall becomes
    $(s-1-k)|\log q| \le V$ (`wallOn_chain_iff`).
  - But for $k \ne 0$ it violates volume compatibility, simultaneous holomorphic expressibility
    and multiradiality (`not_volCompat_chain`, `not_she3_chain`, `not_multiradial3_chain`).
  - Such a distortion cannot arise from Galois-theoretic or anabelian identifications
    (`not_anabelianScaling_qScale_zpow`; `AnabelianScaling.shift_eq_zero`).

**Consequence [D].** In the repository's formalisation, the question "may the copies be
identified?" is immaterial to Step (xi). Retaining distinct copies changes nothing unless the
transports distort volume, and a distortion contradicts statements of [IUT-III] itself.

### 3.4 Degree scaling along the $\Theta$-link

- The value-group portion of a $\Theta$-link rescales degrees by exactly $1/s$
  ([L] `ThetaLink.val_apply`; `ThetaLink.scaling_iff`, modelling [IUT-II], Cor. 4.10(v)).
- The $\Theta$-pilot and $q$-pilot objects are not isomorphic within one global realified
  Frobenioid ([L] `not_iso_in_frobenioid`).
- The associated "hexagon" commutes if and only if $s = 1$ ([L] `hexagon_commutes_iff`).

### 3.5 The variant versus (SS)

The published right-hand side is the hull of a *union* of possible images. It exceeds
$\operatorname{vol}(\mathrm{LGP}\cdot \mathrm{hull}(\mathrm{VC}(I)))$ by a gap $\Delta(D) \ge 0$
([L] `gap_nonneg`). This gap is a weighted sum of (Ind2)-enlargements at the bad residue
characteristics ([L] `gap_eq`); whether it is positive is open.

The variant $a \le B$ is accordingly weaker than (SS) by $\Delta(D)$. It is nevertheless also
not derivable from the package, since `family` leaves $R$ free subject to $V - s a \le R$.

---

## 4. The source-level comparison rounds of 27 October 2026

### 4.1 Procedure and outcomes

Following a "source-faithful restart", the repository's orchestrating agent (Codex) adopted
three rules:
- the model `Thm311` is not to be identified with the published theorem;
- earlier results enter only as labelled inputs;
- no premise equivalent to the target may be assumed.

Four tasks were sent to Aristotle. Each was reviewed by Codex as **partial/refused**:

| Task | Material supplied | Principal return |
|---|---|---|
| `9e34e515` | paraphrase only; no source access | abstract counterexample package ($a=1$, $B=0$); "approximate witness" condition, which is equivalent to the target |
| `4344cc9b` | seven excerpts of [IUT-III] | page-cited source ledger; condition (DOM); the remaining step is the clause of (xi-f) |
| `7664c78d` | nine excerpts, incl. Prop. 1.2, 3.5, Rem. 3.9.4–3.9.5 | $E^S$-quotient lemmas [A]; Ism preserves Haar measure [A]; ambiguity R1/R2 of the closed-loop sentence |
| `966e880c` | digest of [FrdII] Ex. 5.6 | readings (A)/(B)/(C) of local-global membership: inert / target-equivalent / stronger and unsupplied |

### 4.2 What these rounds established

The rounds produced a useful source localisation [S]. In the excerpts supplied, the passage from
"expressible relative to the 1-column structure" to "the input value lies among the output
volumes" occurs at exactly two places:
1. the clause of Step (xi-f), [IUT-III] p. 184: "constitutes … a construction [perhaps only up to
   some sort of 'approximation'] of the pilot-object log-volume of the input data";
2. the closed-loop sentence of Rem. 3.9.5(ix), [IUT-III] p. 143: the chain of poly-isomorphisms
   "forms a closed loop, i.e., up to the introduction of the 'formal quotient
   indeterminacies'".

Neither place is accompanied by a separate lemma.

The R1/R2 dichotomy for the second passage does not lead to a proof:
- **Reading R1** (closure as poly-isomorphisms of prime-strips): the inequality is not derived.
- **Reading R2** (the $q$-pilot lies in the distinguished class over
  $\det^{\otimes M}(\phi(P_B))$): the sentence *asserts* a property that round 4 shows to be
  equivalent to $a \le B$ in the global realified Frobenioid.

Further reading can therefore locate the assertion, but cannot convert it into a derivation.

### 4.3 Why the procedure could not terminate

Three constraints were jointly in force:
1. a target-equivalent intermediate statement does not count as progress unless independently
   derived;
2. the absence of a supporting clause in the passages read does not count as proof of absence;
3. reconstruction of the Frobenioid foundations (FrdI, FrdII) is parked.

Under (1)–(2), every return is necessarily "partial". Deciding non-derivability from the
*published text*, as opposed to from a formalisation, would require formalising exactly the
material that (3) parks. Each round accordingly ended with a request for one further passage:
Prop. 1.2, then Rem. 3.9.5(v)–(vi), then [FrdII] Ex. 5.6, then [FrdI].

There was also a coordination gap. The prompts sent to Aristotle did not mention §3.2–§3.3.
Rounds 1–3 re-derived weaker forms of them:

| Aristotle return | Already in the repository as |
|---|---|
| counterexample package | `exists_package_not_xi` |
| "(P2): $a \le B$ iff $\delta \ge a-t$" | `xi_iff`, with $t = s a$ |
| quantitative form of (DOM) | (SS) |

---

## 5. Simplifications, and the one point that remains

### 5.1 Catalogue

The model's documented simplifications (`Iut/LogLink/README.md`, `Iut/ThetaLink/README.md`,
`Iut/HodgeTheater/README.md`, sections "Scope decisions" and "Simplifications") include:

1. Local fields in place of Frobenioids; principal units $1+\mathfrak m$ in place of
   $\mathcal O^\times_{\bar k}$ with its $\Pi_v$-action; the factor $(2p)^{-1}$ in place of
   $(p^*)^{-1}$.
2. At archimedean places, only the log-links, the log-shell and (Ind3); the angular and radial
   log-volumes are omitted.
3. The anabelian reconstruction algorithms ([AbsTopI–III], [EtTh]) are not formalised (roadmap
   package P17).
4. The $\Theta^{\times\mu}_{\mathrm{LGP}}$-link is identified with the
   $\Theta^{\times\mu}_{\mathrm{gau}}$-link, by [IUT-III] Rem. 3.8.2.
5. **The output law is posited.** `theaterAlg` (`Iut/HodgeTheater/Wall.lean:91`) sets
   `out _ S := lgp D S.1`. It does not construct the output from the LGP-monoids, capsules and
   processions.
6. **The $\Theta$-pilot region is constructed by hand.** `Iut/Concrete/ThetaRegion.lean` builds
   it after the shape of Theorem 3.11(i)(a): theta values $q^{j^2}$ on tensor packets of
   log-shells, (Ind2) enlarged to all $\mathbb Z_p$-lattice automorphisms of the factors,
   (Ind1) as label permutations, and procession weights. The multiradial roadmap
   (`Iut/Multiradial/ROADMAP.md`, interface 40) records that milestone MR30 must prove that the
   possible images of the constructed $\Theta$-pilot lie in this region. This has not been done.

### 5.2 Reasons

The recorded reasons fall into three classes:
- **Absent foundations.** None of the required foundations exists in Mathlib, and the
  milestone chain to a constructed Theorem 3.11 (MR6 → … → MR30) is very large.
- **Judged volume-neutral.** Simplifications such as 1, 2 and 4 were judged not to affect
  log-volumes.
- **A different original goal.** The project began as a *statement* project, with Step (xi)
  isolated as an explicit hypothesis. Source-faithful auditing of the model was not part of
  that goal.

### 5.3 Which simplifications matter

By the reduction theorem of §3.3, Step (xi) depends on the model only through two things:
- **(i) the volume distortion of the transports.** Within the model this is excluded by the
  anabelian origin of the Kummer identifications and by Prop. 3.9.
- **(ii) the per-output volume law.**

Simplifications 1–4 bear on Step (xi) only insofar as they affect (i). Simplifications 5 and 6
bear on (ii), which is therefore **the single point at which the model is not yet bound to the
source**.

### 5.4 The lemma that would settle it

> **Target Lemma 5.1 (not proved).**
> - *Inputs:* the statements of [IUT-III] Theorem 3.11(i)(a),(b), (Ind1)–(Ind3) as defined in
>   Prop. 1.2(vi)–(viii) and Prop. 3.5(ii), and Prop. 3.9(i)–(iv).
> - *Claim:* every possible image of the $\Theta$-pilot, before passage to the hull, has
>   procession-normalised log-volume $s\cdot a + \operatorname{vol}(S)$ for an admissible
>   (Ind3)-region $S$.

This lemma requires only the *statements* of Theorem 3.11 and the cited propositions. It does
not require the construction of the multiradial algorithm (MR30), and so lies within the
critical-path scope.

We expect it to hold [D]. Each ingredient of a possible image acts on log-volume in an
elementary and known way:

| Ingredient | Effect on normalised log-volume | Basis |
|---|---|---|
| multiplication by $q^{j^2}$ on a log-shell factor | translation by the valuation; the procession average gives $s\cdot a$ | scaling of Haar measure |
| (Ind2): Ism on each factor independently | none on a single region | [A] `measure_image_eq_of_preserves` |
| (Ind1): label permutations | none (weights preserved) | [L] `tupleWeight_comp_perm` |
| (Ind3): inclusion in log-shells | upper bound only | the "$\exists S$" of Step (xi) |
| log-link iterates | none | [S] Prop. 3.9(iv), "precisely compatible" |
| Kummer identifications | distortion $0$ | [L] `AnabelianScaling.shift_eq_zero` |

Two outcomes are possible:
- **If Lemma 5.1 is proved,** the model's output law becomes a consequence of the source
  statements. Then §3.2–§3.3 yield: *from the statements of Theorem 3.11 and the cited earlier
  results, without identification of copies, Step (xi) is not derivable, and it is equivalent to
  an inequality of Szpiro strength.*
- **If it fails,** the failure identifies precisely the component of Theorem 3.11(i) responsible
  for a deviation from the ThetaShift law. That would be the only remaining candidate for the
  structure that, according to [Mo18], the simplification discards.

---

## 6. The strategy of commit `b4cf69a2`, and an obstruction

### 6.1 Summary of the attempt

The note `verification/source-faithful-restart/independent-comparison-attempt-20261027.txt`
is marked "Status: NOT PROVED". It contains three things.

**(a) A criterion.** Let $d$ denote arithmetic degree in the global realified Frobenioid of a
number field. The note derives the criterion
$$\operatorname{Hom}_{\mathrm{lin}}(A_\alpha, A_\beta) \neq \varnothing \iff d(\alpha) \le d(\beta). \tag{2}$$
It is cited to [FrdI] Thm. 5.2(i), Prop. 5.3 and Thm. 6.4(i), using $\ker d = P$, the span of
principal divisors. By the same argument with zero effective divisor, $A_\alpha \cong A_\beta$
if and only if $d(\alpha) = d(\beta)$. The note itself observes that (2) makes the existence of
a linear morphism from the $q$-pilot to the hull determinant *equivalent* to $a \le B$.

**(b) An example.** Over $\operatorname{Spec}\mathbb Z$, take
$L = (\mathbb Z, \|1\| = 1)$ of degree $0$ and $M = (\mathbb Z, \|1\| = e)$ of degree $-1$.
- At every place they are locally isometric.
- Nevertheless there is no global linear morphism $L \to M$.

Hence membership in the unrestricted local-global collection of [IUT-III] Rem. 3.9.5(ix) does
not imply the degree inequality. This settles reading (A) of §4.1.

**(c) A diagram.** The note proposes two routes:
- **Route A:** transport the relation "$\Theta$-pilot → source hull determinant" along the
  global realified portion $T$ of the $\Theta$-link.
- **Route B:** the column-1 multiradial hull determinant $D$.

It then asks for an effective comparison $T(H') \to D$, where $H'$ is the source hull
determinant. The note records this comparison as open.

### 6.2 An obstruction

**Hypotheses.**
- **(H1)** $T$ is an equivalence between the global realified Frobenioids of columns $0$ and $1$.
  There is a constant $c > 0$ with $d_1(T X) = c\, d_0(X)$ for all objects $X$. This is [FrdI]
  Thm. 6.4(ii) as cited in §6.1 of the note under review; the repository models it in
  `scaling_iff`.
- **(H2)** $T(\Theta') \cong Q$, where $\Theta'$ is the $\Theta$-pilot in column 0 with
  $d_0(\Theta') = s\cdot a$, and $Q$ is the $q$-pilot with $d_1(Q) = a$.
  Sources: [IUT-III] Cor. 3.12, Step (i) [S]; [IUT-II] Cor. 4.10; [L] `pilot_degrees`.
- **(H3)** Criterion (2) holds in both columns.
- **(H4)** $H'$ is the column-0 hull determinant of the same multiradial output whose column-1
  hull determinant is $D$. Consequently $d_0(H') = d_1(D) = B$, because mono-analytic
  log-volumes are invariant under the permutation poly-isomorphism
  $0,\circ \cong 1,\circ$ ([S] Prop. 3.9(i),(ii)).

**Proposition 6.2 [D].**
- **(a)** $c = 1/s$.
- **(b)** Assume (H4). An effective linear morphism $T(H') \to D$ exists if and only if
  $B \ge 0$. Moreover, $T(H') \cong D$ if and only if $B = 0$.
- **(c)** Without (H4): there is an object $H'$ of the column-0 global realified Frobenioid
  admitting linear morphisms $\Theta' \to H'$ and $T(H') \to D$ if and only if $a \le B$.

*Proof.*
- **(a)** By (H1) and (H2), $c \cdot s a = d_1(T\Theta') = d_1(Q) = a$. Since $a \neq 0$, this
  gives $c = 1/s$.
- **(b)** By (a) and (H4), $d_1(T H') = B/s$. By (2), the morphism exists if and only if
  $B/s \le B$, that is, $B(1/s - 1) \le 0$. Since $s > 1$, this holds if and only if $B \ge 0$.
  Isomorphism holds if and only if $B/s = B$, that is, $B = 0$.
- **(c)** Suppose both morphisms exist. By (2), $s a \le d_0(H')$ and $d_0(H')/s \le B$, hence
  $a \le B$. Conversely, the realification contains objects of every real degree. If $a \le B$,
  choose $H'$ with $d_0(H') = sB$; then $sa \le sB$, and $d_1(T H') = B \le B$. $\square$

**Interpretation.**
- [IUT-III] reduces at the outset of the proof of Corollary 3.12 to the case $B < 0$ (p. 174)
  [S]. When $B \ge 0$ the inequality $a \le B$ is trivial, since $a < 0$.
- Hence, under (H4), the arrow required by the diagram exists exactly when the conclusion is
  vacuous.
- Following Route A alone yields only $a \le B/s$, that is, $s a \le B$. This says that the
  $\Theta$-pilot lies below its own hull, which holds trivially.
- Without (H4), the diagram is equivalent to the target, by (c).

This is the dichotomy of [SS], expressed in the Frobenioid language of the attempt itself: if
the factor $s$ is tracked, the inequality obtained is trivial; if it is suppressed, $s$ is being
identified with $1$. Compare [L] `hexagon_commutes_iff`.

**Scope.** Proposition 6.2 obstructs one proof strategy. It is not a refutation of
Corollary 3.12. Hypotheses (H1) and (H4) should be checked verbatim against [FrdI] Thm. 6.4(ii)
and [IUT-III] Prop. 3.9(i),(ii) before the proposition is recorded as binding.

---

## 7. Assessment

### 7.1 Established

1. **Independence from the formalised theorem.** Relative to the repository's formalisation of
   Theorem 3.11, Step (xi) is independent; over that formalisation it is equivalent to (SS); and
   (SS) for all data implies abc (§3.2). [L]
2. **Identification of copies is immaterial.** Under the volume compatibilities that [IUT-III]
   asserts, keeping the copies distinct does not alter this conclusion (§3.3). [L]
3. **Source localisation.** In the supplied source, the decisive passage occurs at two loci,
   each of which asserts rather than derives (§4.2). [S]
4. **Obstruction.** The Frobenioid-diagram strategy of `b4cf69a2` cannot yield a non-vacuous
   inequality under (H1)–(H4) (§6.2). [D]

### 7.2 Not established

1. **The truth or falsity of (SS), or of Corollary 3.12, for genuine data.** These are
   statements of Szpiro/abc strength. Non-derivability from Theorem 3.11 does not imply falsity.
2. **Circularity of the published argument.** What has been shown is that the inference is
   asserted rather than derived at the two loci of §4.2. Whether the published argument is
   instead *circular* is a separate claim, and it has not been demonstrated.
3. **The faithfulness of the output law.** This is Target Lemma 5.1, which remains to be proved
   (§5.4).

### 7.3 On the expected effect of further formalisation

Formalising Lemma 5.1 cannot render the inference from Theorem 3.11 to Corollary 3.12 valid if it
is not. Formalisation decides; it does not alter validity. On the evidence of §5.4, the expected
outcome is that the conclusion of §7.1(1) transfers from the model to the statements of the
source.

### 7.4 A diagnostic

[IUT-III] Step (xi-b) states that the argument uses only IPL, SHE and APT. Step (xi-h) states
that it depends essentially on [EtTh], and that the analogous argument for $N$-th tensor powers
of the $\Theta$-pilot ($N \ge 2$) would yield inequalities "known to be false" [S].

A valid derivation of (xi-e) → (xi-f) must therefore consume some property that fails for
$\Theta^N$. None of the qualitative inputs is sensitive to $N$: IPL, SHE, APT, (Ind1)–(Ind3),
hulls, the closed loop and the $E^S$-formalism all apply verbatim. The formalised conclusions of
Theorem 3.11 see $N$ only through $s \mapsto N s$.

Any proposed derivation should accordingly be asked: *which step fails for $\Theta^N$?*

---

## 8. Recommendations for the critical path

1. **Discontinue the open-ended passage search of §4.** It has no termination criterion under
   the rules of §4.3.
2. **Prove Target Lemma 5.1** from the statements of Theorem 3.11(i)(a),(b), Prop. 1.2(vi)–(viii),
   Prop. 3.5(ii) and Prop. 3.9, taken as inputs. This is the single remaining item that binds the
   model to the source for Step (xi).
3. **Carry out a clause-by-clause audit.** Map each clause of Theorem 3.11(i)–(iii),
   Rem. 3.11.1(iii)–(v) and Prop. 3.9 to a field of `Thm311Package`, and verify that `family`
   satisfies each. Any clause that `family` violates for some $V < (s-1)a$ is, by definition, new
   information and should be added as a field.
4. **Record Proposition 6.2** in `verification/source-faithful-restart/critical-path-311-to-312.json`
   as an obstruction to the strategy of `b4cf69a2`, after verifying (H1) and (H4) against the
   source.
5. **Supply §3 to any further remote request.** This includes `Iut/WallEquiv/README.md` and
   `NonDerivable.lean`. The restriction "do not identify the model with the published theorem"
   is appropriate; withholding the sharpest available results is not.
6. **Apply the diagnostic of §7.4** when reviewing any proposed derivation.

---

## References

- [IUT-II] S. Mochizuki, *Inter-universal Teichmüller Theory II: Hodge–Arakelov-theoretic
  Evaluation*, Publ. Res. Inst. Math. Sci. 57 (2021).
- [IUT-III] S. Mochizuki, *Inter-universal Teichmüller Theory III: Canonical Splittings of the
  Log-theta-lattice*, Publ. Res. Inst. Math. Sci. 57 (2021). Page numbers as in the RIMS
  preprint version used for the supplied excerpts.
- [IUT-IV] S. Mochizuki, *Inter-universal Teichmüller Theory IV: Log-volume Computations and
  Set-theoretic Foundations*, Publ. Res. Inst. Math. Sci. 57 (2021).
- [FrdI], [FrdII] S. Mochizuki, *The Geometry of Frobenioids I, II*, Kyushu J. Math. 62 (2008).
- [EtTh] S. Mochizuki, *The Étale Theta Function and its Frobenioid-theoretic Manifestations*,
  Publ. Res. Inst. Math. Sci. 45 (2009).
- [AbsTopI–III] S. Mochizuki, *Topics in Absolute Anabelian Geometry I–III*.
- [SS] P. Scholze, J. Stix, *Why abc is still a conjecture*, manuscript (2018).
- [Mo18] S. Mochizuki, *Report on discussions, held during the period March 15–20, 2018,
  concerning inter-universal Teichmüller theory (IUTch)* (2018).

## Appendix: artifacts cited

| Item | Location |
|---|---|
| Model Theorem 3.11, Step (xi) | `Iut/LogLink/Thm311.lean` (`Thm311`, `thm311_model`, `XiPrinciple`, `variant_of_thm311`) |
| Non-derivability | `Iut/WallEquiv/NonDerivable.lean` |
| Table of equivalent formulations | `Iut/WallEquiv/README.md` |
| Multi-container model, distortion | `Iut/Wall/MultiContainer.lean`, `Iut/Wall/MultiConstraints.lean` |
| Anabelian origin of Kummer identifications | `Iut/LogLink/GalKummer.lean` |
| $\Theta$-link degree scaling | `Iut/ThetaLink/Link.lean` (`val_apply`, `scaling_iff`) |
| Hexagon | `Iut/Wall/Pilots.lean` (`hexagon_commutes_iff`) |
| Gap between variant and (SS) | `Iut/WallEquiv/Gap.lean` |
| Posited output law; hand-built region | `Iut/HodgeTheater/Wall.lean` (`theaterAlg`); `Iut/Concrete/ThetaRegion.lean` |
| Multiradial roadmap | `Iut/Multiradial/ROADMAP.md`, `Iut/Multiradial/Spec.lean` |
| Aristotle returns (27 Oct.) | `verification/aristotle-five-kernels-20261025/global-dispatch/critical-path-311-312-20261027/tasks/` (commit `f128f964`) |
| Latest attempt | `verification/source-faithful-restart/independent-comparison-attempt-20261027.txt` (commit `b4cf69a2`) |
| Critical-path record | `verification/source-faithful-restart/critical-path-311-to-312.json` |
