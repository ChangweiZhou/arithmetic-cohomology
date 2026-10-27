# Critical path IUT III: Theorem 3.11 → Corollary 3.12, Step (xi-e) → (xi-f)

Status summary (each part judged on its own):

| Part | Status |
|---|---|
| A — inference trace and dependency table | **Partial, limited by the source.** The structure of the inference and the dependency table are worked out from the request's paraphrase. No passage of the PDF could be read (see the ledger), so no quotation or printed page number is verified. |
| B — proof of the missing comparison, or an obstruction | **Obstruction found for the explicit abstract package.** The package (output lower interval, a prime-strip relation from every output to the input, Ind1/Ind2 invariance, Ind3 upper inequality) does **not** imply \(a \le B\). There is a formal counterexample. The weakest extra property that suffices is identified (an approximating volume witness), and it is shown to be both sufficient and necessary within the package. Whether genuine Theorem 3.11 / Proposition 3.9 / (xi-g) supply that property **could not be decided** without the text. |
| C — formal kernel | **Done (small, conditional).** `RequestProject/CriticalPathComparison.lean`. It builds, contains no `sorry`, and uses only standard axioms. It verifies abstract order-theoretic statements only, **not** their interpretation in IUT. |

Corollary 3.12, E, hJoint and any integration with the original source are **not** proved here and are not claimed.

---

## 0. Source-read ledger (honest)

* **Attempted:** downloading the official May 2020 PDF from
  `https://www.kurims.kyoto-u.ac.jp/~motizuki/Inter-universal%20Teichmuller%20Theory%20III.pdf`.
  **Result: inaccessible.** No network connection to the host was available in this session.
* **Passages actually read: none.** I read no part of Theorem 3.11, Remark 3.11.1(iii)–(v), Corollary 3.12 Steps (x), (xi-a)–(xi-h), (xii), Proposition 3.9 or Remark 3.9.5 in the primary source during this session.
* **What the analysis uses:** (i) the request's own paraphrase (Steps (x), (xi-a)–(xi-g), (xii)), and (ii) general, well-known public background: the Θ-link is defined through an isomorphism of \(\mathcal F^{\Vdash\times\mu}\)-prime-strips; local realified value monoids are determined only up to positive scaling; and a public objection about exactly this step exists (Scholze–Stix, 2018). Anything in (ii) is my recollection and is **marked "unverified"** where it carries weight.
* **Printed page numbers:** none can be given with confidence. I do not supply page numbers, to avoid inventing them. Every "location" below is a step/statement label as named in the request.

Every conclusion below is therefore **conditional on the paraphrase being faithful**. The decisive open question (§B.4) can only be settled by reading the cited text.

---

## A. Precise inference and minimal dependency table

### A.1 Objects, domains, normalizations

* **Container.** Column 1 of the log-theta lattice carries its arithmetic holomorphic structure. The relevant objects are regions in the (procession-normalized) mono-analytic log-shells, together with the localizations of arithmetic vector bundles that they determine ((xi-c)/(xi-d)).
* **Volume function.** \(\mathrm{vol}\) is the procession-normalized log-volume. For a determinant of rank \(n\), take the \(m\)-th positive tensor power and divide by \(mn\). This normalization is **positively homogeneous**, so it rescales every compared quantity in the same way and **does not change the direction** of any inequality below. This was checked as an abstract point, not against the text.
* **Input value.** \(a=-|\log(\underline{\underline q})|\in\mathbb R\) is the volume of the q-pilot. (xi-g) says it can be computed in two equivalent ways. Read as (I) the global degree of the q-pilot arithmetic line bundle in the global realified Frobenioid and (II) the normalized log-volume of the associated region (interpretation unverified).
* **Output set.** \(\mathcal O\) is the set of possible outputs of the multiradial algorithm of Theorem 3.11 applied to the column-0 theta pilot, taken up to Ind1/Ind2/Ind3, after the holomorphic hull. By (xi-d), \(\{\mathrm{vol}(X):X\in\mathcal O\}=\{\lambda\in\mathbb R:\lambda\le B\}\), where \(B=-|\log(\underline{\underline\Theta})|\in\mathbb R\cup\{+\infty\}\) and \(B\ne-\infty\).
* **Relations.** These must be kept apart:
  * (R1) an **isomorphism of prime-strips** (the Θ-link of (xi-a); IPL);
  * (R2) **volume compatibility on specified objects**: invariance under Ind1/Ind2, the upper inequality under Ind3, and compatibility with the vertical log-Kummer correspondence (Thm 3.11(ii), final part; Prop. 3.9(iv));
  * (R3) the claim that the **particular** value \(a\) is attained, or bounded, by \(\mathcal O\).

### A.2 The inference, step by step

1. **(x)** Theorem 3.11 gives a multiradial description of the theta pilot. Its log-volumes are invariant under Ind1/Ind2, Ind3 gives an upper inequality, and the volume is compatible with log-Kummer (Prop. 3.9(iv), Thm 3.11(ii)). *Consumes:* quoted input. *Produces:* \(\mathrm{vol}\) is well defined on \(\mathcal O\) and lands in an upper-bounded set.
2. **(xi-a)** A single horizontal Θ-link relates the column-0 theta pilot to the column-1 q pilot. *Consumes:* the definition of the Θ-link (prime-strip isomorphism, R1). *Produces:* a relation (R1) between an object in column 0 and the q pilot.
3. **(xi-b)** IPL/SHE/APT (Remark 3.11.1(iii)–(v)) let the algorithm's input be the prime-strip, express both sides in the column-1 holomorphic structure, and transport the algorithm across the link. Hidden theta-specific structure is temporarily forgotten. *Produces (as paraphrased):* every output possibility is described in column-1 terms and is R1-related to the q-pilot. *Does not produce:* any statement about volumes across R1.
4. **(xi-c)/(xi-d)** The holomorphic hull, localizations of vector bundles and determinants give a numerical output set, the lower interval \(\{\lambda\le B\}\). *Consumes:* (R2) and the normalization in A.1.
5. **(xi-e)** The output possibilities are related to the input value \(a\) through prime-strip isomorphisms, with operations expressible in the column-1 structure while \(a\) is held fixed.
6. **(xi-f)** "This constructs the input value, possibly up to approximation." Hence \(a\in\{\lambda\le B\}\), i.e. \(a\le B\).

The step from 5 to 6 needs a statement of type **R3**. Steps 1–5, as paraphrased, deliver only R1 (a relation) and R2 (volume behaviour **along the Ind and vertical log-Kummer moves**). R2 says nothing about the **horizontal** R1 relation between a specific output possibility and the q-pilot.

### A.3 Minimal dependency table

| # | Needed fact | Source location (label only; text unread) | Kind | Consumed by |
|---|---|---|---|---|
| D1 | Multiradial algorithm, output up to Ind1/Ind2/Ind3 | Thm 3.11(i)–(iii) | (1) quoted input | (x), (xi-c) |
| D2 | log-volume invariant under Ind1/Ind2, upper inequality under Ind3 | Cor 3.12 Step (x), based on Thm 3.11 | (1) quoted input | (xi-d): the lower-interval shape |
| D3 | log-volume compatible with log-links / log-Kummer correspondence (vertical) | Prop 3.9(iv); Thm 3.11(ii), final part | (1) quoted input | (x), (xi-d): independence of vertical position |
| D4 | IPL, SHE, APT | Remark 3.11.1(iii)–(v) | (1) quoted input (remarks) | (xi-b), (xi-e): R1 relation and common container |
| D5 | Output volumes \(=\{\lambda\le B\}\), hull, determinant normalization | Cor 3.12 (xi-c)/(xi-d) | (2) new in 3.12 | (xi-f): target set |
| D6 | Two equivalent computations of \(a\) (global degree = normalized log-volume) | Cor 3.12 (xi-g) | (2) new in 3.12 | **needed at (xi-f)**, so that \(a\) and \(\mathrm{vol}\) on \(\mathcal O\) are the *same* invariant |
| D7 | Local identifications leave scaling ambiguity; global realified Frobenioids fix it | Cor 3.12 Step (xii) | (2) new in 3.12 | Explains why R1 alone is volume-blind locally |
| D8 | Remark 3.9.5 | Remark 3.9.5 | content unknown to me (unread) | Not used in this analysis |
| **VC** | **Volume compatibility across the horizontal R1 at the pilot.** For every \(\varepsilon>0\) there is \(X\in\mathcal O\) with \(\mathrm{vol}(X)\ge a-\varepsilon\). Equivalently, the output possibility that represents the transported theta pilot has column-1 log-volume at least \(a\), up to approximation. | Not found among D1–D7 *as paraphrased* | **(3) potentially unstated premise.** It may be supplied by D3+D6 in the genuine text; this is unverified | (xi-e) → (xi-f) |

### A.4 Answers to the specific questions in A

* **Relation vs volume compatibility vs attainment.** R1 is an isomorphism of prime-strips. R2 is volume behaviour along Ind moves and vertical log-Kummer moves. R3 (attainment or bound) needs VC, which is a statement about R1 **and** \(\mathrm{vol}\) together.
* **Do SHE/IPL/APT supply a value-preserving realization?** *As paraphrased, no.* IPL makes the prime-strip the input. SHE puts both sides in one holomorphic container, so a common \(\mathrm{vol}\) exists. APT transports the *algorithm*. None of them asserts \(\mathrm{vol}(\text{transported pilot})\ge a-\varepsilon\). Whether the genuine Remark 3.11.1 text contains such an assertion: **undetermined (text unread).**
* **Determinant/tensor normalization.** It is homogeneous of degree 1 in the volume, so it preserves the direction of inequalities. It is not where the gap lies.
* **Global degree vs local log-volume.** D6 identifies the two **for the q-pilot inside column 1**. VC additionally needs the column-1 log-volume of the **output possibility** to be at least the global degree that the Θ-link carries over. The Θ-link matches realified Frobenioids, which have degrees. The multiradial output is a log-shell region, which has a log-volume. These are a priori two different invariants of two different objects.
* **Vertical log-Kummer mismatch.** D3 concerns *regions* under log-links. A Frobenioid-theoretic pilot object is not itself preserved by the log-link. So D3 alone cannot move \(a\) (a degree) across the vertical line. It must be combined with D6 at a fixed vertical position.
* **No commutative-ring transport across alien structures** is assumed anywhere in this analysis.

---

## B. Minimal missing comparison: what suffices, and the obstruction

### B.1 Direction of inequalities

Because \(\mathcal O\)'s volume set is a **lower** set \(\{\lambda\le B\}\), the useful kind of witness is an output possibility with volume **at least** \(a\), up to \(\varepsilon\). An output of volume \(\le a\) gives no information. The Ind3 upper inequality is consistent with this: it only makes actual volumes smaller than the computed bound.

### B.2 What is sufficient (all proved formally, §C)

* **Exact witness.** Some \(X\in\mathcal O\) with \(\mathrm{vol}(X)\ge a\). This is **not required**.
* **Approximate witness (weakest).** For every \(\varepsilon>0\) there is \(X\in\mathcal O\) with \(a\le\mathrm{vol}(X)+\varepsilon\). Then \(a\le B\). Topology/order meaning: \(a\le\sup\{\mathrm{vol}(X)\}\) in the order topology of \(\overline{\mathbb R}\). Since \((-\infty,B]\) is closed, this gives \(a\le B\). "Approximation" of objects in some topology on regions suffices **only if** the volumes satisfy \(\limsup\mathrm{vol}(X_n)\ge a\); convergence of regions without that volume control is not enough.
* **Volume-monotone transport.** If R1 never increases volume from the input to the output side, then \(a\le\mathrm{vol}(X)\le B\) for any \(X\in\mathcal O\). Here \(\mathcal O\ne\varnothing\) because \(B\ne-\infty\).
* **\(B=+\infty\).** Then \(a\le B\) holds trivially, and the corollary's inequality has no content in that case.
* **Necessity.** Given (xi-d), the approximate witness condition is *equivalent* to \(a\le B\). So it is exactly the weakest additional property. (This equivalence alone is not progress on 3.12. It only calibrates what must be supplied.)

### B.3 Obstruction: counterexample to the explicit abstract package

**Package** (`XiPackage` in the kernel): objects, a volume \(\mathrm{vol}\), an output set \(\mathcal O\), an input object \(Q\), and \(B\in\overline{\mathbb R}\setminus\{-\infty\}\), together with:

* an equivalence relation R1 ("prime-strip isomorphic");
* Ind1/Ind2 moves preserving \(\mathrm{vol}\), and Ind3 moves not increasing it;
* \(\mathrm{vol}(\mathcal O)\subseteq(-\infty,B]\), and \(\mathcal O\) fills every \(\lambda\le B\);
* \(\mathcal O\) is closed under Ind moves;
* every \(X\in\mathcal O\) is R1-related to \(Q\) (this is (xi-e)).

**Counterexample.** Objects \(=\mathbb R\), \(\mathrm{vol}=\mathrm{id}\), \(\mathcal O=(-\infty,0]\), \(Q=1\), \(B=0\), and R1 = all pairs. Every field holds, yet \(a=1>0=B\).

This is the abstract form of the Step (xii) phenomenon. A relation that factors through local prime-strip data does not see volume, because local realified value monoids admit positive rescalings (background, unverified as a quotation). **What the package omits:** VC, i.e. any link between R1 and \(\mathrm{vol}\) at the q-pilot. **This is not a refutation of Corollary 3.12.** It shows only that (xi-e), read as "related by prime-strip isomorphisms + volume behaviour along Ind/vertical moves", is insufficient. The genuine theorem may contain more.

### B.4 What extra theta/global data would be indispensable

To close (xi-e) → (xi-f), the cited inputs must provide **VC**. Concretely, a theorem of the form:

> *(Needed statement.)* Let \(X_\Theta\in\mathcal O\) be the output possibility obtained by applying the column-1 operations of (xi-c) (holomorphic hull, determinant, normalized tensor power) to the image of the theta pilot under the Θ-link (global realified Frobenioid portion included). Then its procession-normalized column-1 log-volume satisfies \(\mathrm{vol}(X_\Theta)\ge a\), or \(\ge a-\varepsilon\) for every \(\varepsilon>0\). Here \(a\) is the global degree of the q-pilot as in (xi-g).

The natural candidates for supplying it are (i) the **global realified Frobenioid** portion of the Θ-link (Step (xii)) together with (ii) the identification D6 ((xi-g)) and (iii) D3 applied at a fixed vertical position. Whether the published Theorem 3.11 / Proposition 3.9 statements actually give \(\mathrm{vol}(X_\Theta)\) **as the transported degree**, and not as an independently computed log-volume of a region that the algorithm describes only up to Ind, is **the precise point I could not check**. It is also the point of the well-known public disagreement (background, unverified here).

---

## C. Formal kernel

* **File:** `RequestProject/CriticalPathComparison.lean`, namespace `CriticalPath311To312`.
* **SHA256:** `d38408f7efba490de65da23655371362117b1aa9e444a6b20164b9d7aeb2555f`
* **Imports:** `public import Mathlib` only. No other project file is imported or modified.
* **Toolchain:** Lean 4.28.0 (commit `7e01a1bf5c70`), Mathlib `v4.28.0` (commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`). This was **not** checked under the recipient's Lean 4.32 pin; that check is still needed.
* **Build:** `lake build RequestProject.CriticalPathComparison` → `Build completed successfully`, with no errors or warnings in this file. A source search finds no `sorry`, `admit`, `axiom`, `unsafe` or `implemented_by`. (A full default-target build of the project still fails, on the pre-existing, unrelated `RequestProject/KummerNormalization.lean`, which was not touched.)
* **Exported statements and `#print axioms`** (each depends only on `[propext, Classical.choice, Quot.sound]`):
  * `XiPackage.counterexample : ∃ P : XiPackage, ¬ ((P.vol P.qPilot : EReal) ≤ P.B)`
  * `XiPackage.le_of_approx_witness` — the approximate witness implies \(a\le B\) (in `EReal`, including \(B=+\infty\))
  * `XiPackage.le_of_rel_vol_mono` — volume-monotone R1 implies \(a\le B\)
  * `XiPackage.le_iff_approx_witness` — the approximate witness is necessary and sufficient
  * `XiPackage.output_nonempty` — helper (uses \(B\ne-\infty\))
* **Visible assumptions:** every source assumption is a labelled field of `XiPackage`, with its step label in the docstring. No field is equivalent to \(a\le B\) or to VC. The counterexample shows this: all fields hold while \(a\le B\) fails.
* **Interpretation caveat:** Lean checks only these abstract conditional statements. It does not check that `XiPackage` faithfully models genuine Theorem 3.11 or Corollary 3.12.

---

## What remains

1. Read the cited passages of the official PDF: Thm 3.11 (esp. (ii), final part), Remark 3.11.1(iii)–(v), Cor 3.12 Steps (x), (xi-a)–(xi-h), (xii), Prop 3.9(iv), Remark 3.9.5. Record printed page numbers and quotations.
2. Decide whether those statements contain **VC** (§B.4), i.e. a value-preserving or approximating realization tying the Θ-link's transported global degree to the column-1 log-volume of an output possibility.
3. If they do, VC can be added as a sourced field and `le_of_approx_witness` closes the order-theoretic step. If they do not, VC is the precise unstated premise of (xi-e) → (xi-f).
4. Re-check the kernel under Lean 4.32.
