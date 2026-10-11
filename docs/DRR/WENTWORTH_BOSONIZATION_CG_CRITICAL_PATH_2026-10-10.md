# Wentworth spin-1 bosonization coefficient $c_g$: minimum critical path

**Date:** 2026-10-10. **Mode:** planning only; NO new analytic result, Lean theorem, or CI success is claimed by this file. This document targets Wentworth (2008), *Precise Constants in Bosonization Formulas on Riemann Surfaces I*, Theorem 1.3. Source: https://math.umd.edu/~raw/papers/bose.pdf. Source's Addendum: https://math.umd.edu/~raw/papers/CAG-Addendum.pdf.

## 0. Freeze the exact target and prevent circular proofs

On a compact Arakelov Riemann surface $M$ of genus $g\ge 1$, put

$$
\mathcal Q(M)=\frac{\det{}'\Delta_{M,\mathrm{Ar}}}{\operatorname{Area}(M,\mathrm{Ar})}.
$$

The normalization in Wentworth (2008) equation (1.1) is

$$
\delta(M)=c_g-6\log\mathcal Q(M).
$$

**Target (Theorem 1.3):**
$$
c_g=(1-g)c_0+gc_1,\quad
c_1=-8\log(2\pi),\quad
c_0=-24\zeta'_{\mathbb R}(-1)+1-6\log(2\pi)-2\log 2.
$$

A real proof needs (i) a constructed delta invariant and a genuine spectral determinant in consistent conventions; (ii) justification that $\delta(M)+6\log\mathcal Q(M)$ is **independent of the surface for fixed genus**, rather than silently defining $c_g$ to equal the desired expression. The pre-existing bosonization/Faltings identity supplies this as an **external paper-relative input**. For an unconditional Lean theorem it needs a proof and an instantiated comparison; never fill it with a custom axiom or a field holding the final equality.

The 2008 $c_g$, 2008 Remark 1.5 $a_{\mathrm{old}}$, and Addendum Definition 3.2 $a_{\mathrm{Add}}$ are **not interchangeable without a normalized comparison**. In particular the Addendum's corrected Proposition 3.3 is
$a_{\mathrm{Add}}(g)+c_g+4(g+1)\log(2\pi)=0$, not the printed equation with an extra $\pi$. The Addendum relates two constants and is **not** an independent shortcut to the numerical $c_g$.

This plan does **not** include the general $B_{g,d}$ coefficients of Wentworth *Part II*, GAGA, Mumford, global arithmetic DRR, Quillen metric comparison, or arbitrary-degree Dolbeault determinants.

## 1. Backward proof graph — the truly indispensable path

```mermaid
flowchart TD
    C["Target: c_g formula (Theorem 1.3)"]
    R["Genus recurrence and base g=1"]
    DL["Delta degeneration (Theorem 1.7 / W2)"]
    QL["Exact log Q degeneration (Proposition 5.1)"]
    BASE["Genus-one c_1 = -8 log(2pi)"]
    EXIST["Genus-only existence/normalization of c_g"]
    FAC["BFK + relative determinant assembly (Proposition 2.5)"]
    JUMP["Jump determinant/length -> 1/2 (Corollary 3.6)"]
    DISK["Exact Dirichlet disk determinant (Wb equation 28)"]
    ANOM["Polyakov-Alvarez boundary anomaly (Lemma 5.2)"]
    MET["Uniform Arakelov plumbing metric (Proposition 4.6)"]
    DTN["Geometric DtN + complex two-sided Fourier + trace ideal (Prop 3.5)"]
    C --> R
    R --> DL
    R --> QL
    R --> BASE
    R --> EXIST
    QL --> FAC
    QL --> JUMP
    QL --> DISK
    QL --> ANOM
    JUMP --> DTN
    ANOM --> MET
```

The **number-changing bottleneck** is Proposition 5.1, rather than the abstract inverse of Lemma 3.3. By (1.1), the delta degeneration (Theorem 1.7), and Proposition 5.1, one gets

$$
c_{g_++g_-}=c_{g_+}+c_{g_-}-c_0,\quad g_+,g_-\ge1,
$$

and hence by taking $g_-=1$,

$$
c_{g+1}-c_g=c_1-c_0.
$$

The exponent cancellation is exact:
$$
A_\delta=\frac{4g_+g_-}{g},\qquad
A_Q=\frac{2g_+g_-}{3g},\qquad A_\delta=6A_Q.
$$

No theta-function construction is required *in addition to* (1.1) for this route. However, the independence-of-moduli assertion used in (1.1) itself must be justified or explicitly designated an external theorem dependency.

## 2. Numerical constant ledger — acceptance contract before big geometry

The proof of Proposition 5.1 is an exact product of **three numerical asymptotics** after determinant factorization:

**D (disk)**, from [Wb, Eq. (28)], source p. 352. Here $\mathcal D_{\mathrm{disk}}(t)=\det_\zeta\Delta_{B_t,\mathrm{Dirichlet}}$ is a boundary Dirichlet determinant, **not** the closed-surface area-normalized $\mathcal Q(M)$:
$
\mathcal D_{\mathrm{disk}}(t)^2
= C_{\mathrm{disk}}|t|^{-1/3},\qquad
\log C_{\mathrm{disk}}
=\tfrac23\log2-\log(2\pi)-4\zeta'_{\mathbb R}(-1)-\tfrac56.
$$

**J (jump)**, source Corollary 3.6: each normalized jump determinant tends to $1/2$, and the ratio appearing in Proposition 2.5 tends to $1/2$. It includes exact circle length, the zero mode, zeta scaling and the two real $\pm n$ orientations. Scalar multiplier estimates alone do NOT produce this limit.

**A (anomaly)**, source Lemma 5.2, with $A_Q=2g_+g_-/(3g)$:
$$
S_+(t)+S_-(t)=(A_Q-\tfrac13)\log|t|-1+o(1).
$$
The constant $-1$, and in particular the boundary normal derivative term in Polyakov–Alvarez formula (2.4), are essential.

**Coefficient smoke test (must be proved as a *consequence*):**
$$
-\log C_{\mathrm{disk}}-1+\log 2
=4\zeta'_{\mathbb R}(-1)-\tfrac16+\log(2\pi)+\tfrac13\log2
=-c_0/6.
$$

Thus the exact desired determinant degeneration is

$$
\lim_{t\to0}\left[
  \log\mathcal Q(M_t)-A_Q\log|t|
\right]
=\log\mathcal Q(M_+)+\log\mathcal Q(M_-)-c_0/6.
$$

This statement is **Proposition 5.1** and is the central acceptance gate. Do not declare it proved if the disk determinant, jump ratio, anomaly, or BFK formula is a field of unconstructed data.

## 3. Gated work packages, statuses, and exact exit criteria

| Gate | Required theorem producer and source | Current honest status | Exit criterion |
|---|---|---|---|
| **G0 — algebra / conventions** | (1.1), Theorem 1.7 + Proposition 5.1 imply recurrence; numerical constant ledger; distinguish 2008/Addendum $a(g)$ | Constant algebra in existing repository is mostly conditional; none instantiates the geometric identities | Tiny Lean file, minimal imports, theorem from *explicitly named, not hidden* analytic limits; no claim of unconditional bosonization |
| **G1 — normalized closed-surface objects** | Actual Arakelov area, $\delta(M)$, $\det{}'\Delta$, zero-mode normalization and genus-only $c_g$ | Actual closed-surface heat/zeta determinant exists in repository; identification with normalized Arakelov delta / genus-only constant not established | One common surface/metric interface; $\log\mathcal Q$ and $\delta$ genuinely defined and independently related |
| **G2 — determinant gluing** | BFK Theorem B* (source Theorem 1.8) with Dirichlet boundary determinants; apply three times to derive Proposition 2.5 | No verified general boundary Laplacian determinant or BFK gluing theorem located | A genuine geometric gluing theorem with area, length and zero-mode factors checked; not a typed equation assumed as input |
| **G3 — jump asymptotic** | $\det{}'\mathcal N_t/\ell(\gamma_t)\to1/2$, Corollary 3.6 | Lemma 3.3 model now sharp on proper graph and compatible mean-zero sector (PRs #54/#56); Fourier transfer and norm-summable rank-one one-sector operator in main; geometric DtN, two-sided Parseval, trace-ideal and determinant continuity remain missing | Constructed $\mathcal N_t$, $\|\mathcal N_t-2|D|\|_1\to0$ after scaling (on mean-zero), actual Fredholm/zeta determinant continuity, exact universal $\frac12$ |
| **G4 — disk constant** | The exact Euclidean *Dirichlet* disk determinant from [Wb, Eq. (28)] | Existing closed-surface zeta / scaling not a disk-Dirichlet computation; exact constant not proved | Constructed disk spectrum/zeta and exact $C_{\mathrm{disk}}$, with independent Bessel/special-value normalization proof |
| **G5 — anomaly and plumbing geometry** | Polyakov–Alvarez (2.3)–(2.4), uniform Arakelov metric Proposition 4.6, Lemma 5.2 | Neither geometric boundary anomaly nor uniform plumbing Arakelov estimates is verified end-to-end | Explicit $\sigma_t^\pm$, uniform remainder and boundary derivative estimates adequate for the four terms (5.4), (5.6)–(5.8); limit including constant $-1$ |
| **G6 — Faltings delta degeneration** | Theorem 1.7, an input imported from [W2] / Jorgenson, and its compatibility with the exact definition of $\delta$ | Faltings finite graph / Green modules exist; full Riemann-surface delta degeneration not formalized | Independent proved genus-splitting limit with correct $4g_+g_-/g$ logarithmic coefficient |
| **G7 — genus-one anchor** | $c_1=-8\log(2\pi)$ (Wentworth cites Faltings / elliptic analysis) | Formula is stored symbolically in the constant ledger; not derived from genuine elliptic spectral/geometric data | A proved, fully normalized genus-one computation |
| **G8 — coefficient theorem** | Proposition 5.1 + Theorem 1.7 + G1/G7 -> Theorem 1.3 | Not established geometrically | Actual theorem $c_g=(1-g)c_0+gc_1$ for every genus $\ge1$, with all premises discharged |

**Important:** A fully *paper-relative* formalization can begin by expressing G1/G2/G4/G6/G7 as clear theorem **interfaces** corresponding to the cited published results; that only produces a conditional theorem until each is grounded. A *self-contained* mathematical proof must fill these obligations, potentially in independent small modules. No custom axioms, assumed equalities of the target constants, or declaration-renaming from model to geometry.

## 4. What to reuse, and what must not be mistaken for completion

Existing checked or largely checked pieces:
- `RequestProject/Archimedean/ComplexFibreIntegratedZetaDeterminant.lean` and related `HeatConstructedZeta*`: closed-curve spectral determinant machinery (not BFK or boundary determinant).
- `WentworthFourierJump`, `WentworthGalerkinTransferIdentity`: modewise / finite noncommutative elimination.
- `WentworthFourierTransferNuclearCore` / `Identity`: a real one-sector operator as an absolutely norm-summable rank-one series, not a proved Schatten-1 norm on the full circle.
- `WentworthFourierGreen*` and stacked **PR #54 / #56**: maximal graph and sharp mean-zero Green inequality, conditional on specified $Q$; **not** constructed geometric DtN.
- `WentworthConstants_*`, `WentworthReconciliation_*`, constant ledger: normalized symbolic identities and reconciliation conditional on analytic/geometric inputs.

Do **not** spend iterations reproducing:
- finite Fourier energy, Woodbury inverses, or the $\|E^{-1}\|\le1$ model theorem;
- a universal $\ell^2$ forward operator (false on positive collars);
- insertion telescopes and full Deligne/Mumford/Quillen/GAGA/DRR formalization;
- general-purpose 10,000-module rebuilds when a 1–3 producer import closure suffices.

## 5. Next actions (one short review cycle, then selected theorem slices)

**Immediate action A (cheap, at most one short Lean slice):** encode the *target forcing lemma* and the D/J/A numerical smoke test. Use explicit hypotheses named `deltaDegeneration`, `logQDegeneration`, `genusOneAnchor` and `genusConstant`. Report **conditional**, not proved bosonization. This locks normalizations and prevents circularity before investing in geometry. Existing constant algebra should be reused, not reimplemented.

**Immediate action B (architectural spike, read-only before proof development):** check whether Mathlib and repository sources actually construct (i) boundary Dirichlet heat/zeta determinants, (ii) a geometric DtN with Sobolev trace, (iii) trace-class ideals/Fredholm determinants, and (iv) the Arakelov/plumbing metrics. Produce a file-level inventory and an honest "construct / reuse / missing" decision. Do not optimistically assume APIs exist.

**Then choose one geometric vertical slice:**
1. The **closest-to-existing-proofs** is G3: implement two-sided complex Fourier/Parseval, a concrete nuclear trace-ideal certificate for the *composed* remainder, then the actual geometric DtN and determinant/length $\frac12$ limit. Stop if the geometric map has not been constructed: don't keep strengthening coefficient-only estimates.
2. In parallel or next, G4 can be attacked independently: actual disk Dirichlet zeta and exact constant. This is an excellent numerical regression test for normalizations.
3. G5 is likely an equally serious or larger mathematical bottleneck. First isolate the *minimal* metric $C^0$, boundary derivative and curvature convergence inputs used in Lemma 5.2, then prove those from an actual plumbing family—avoid formalizing all theta and prime-form background unless genuinely required.
4. G2/G6/G7 must be explicitly budgeted; do not claim a coefficient theorem by citing them without constructing or importing a proof-bearing statement.

**Stop condition per slice:** exact primary-source statement and conventions; one named producer; focused Lean build; recursive `#print axioms` with standard-only dependencies; proof-object-to-geometric-object identification; one changed gap in this ledger. Failed build -> bisect the current proof, not re-run all 9,000 jobs.

## 6. Explicit recommendation / next decision

Prove the *coefficient forcing lemma* quickly and close it. The **next substantial investment should not be another abstract harmonic inverse**. Perform G2/G3/G4/G5 infrastructure triage, then pursue G3 only if the true boundary geometry can be attached soon; otherwise pivot to G4 or the minimum G5 analytic asymptotics while G2's dependency is designed.

The **real critical path is**:
$$
\boxed{\text{BFK/gluing}+\text{jump }(1/2)+\text{disk constant}+\text{Arakelov anomaly}
\ \Longrightarrow\ \text{Proposition 5.1}
\ \xRightarrow{\ \delta\text{-degeneration},\,c_1\ }\ c_g.}
$$
Together with the noncircular normalization/existence of $c_g$.

Our goal is a verified numerical $c_g$, not maximum Lean line count.
