# Reconciling the Deligne-constant conventions across DRR, Jorgenson and Wentworth

*27 October 2026. Prepared with Claude Code from R. A. Wentworth, "Addendum to 'Gluing formulas
for determinants of Dolbeault Laplacians on Riemann surfaces'" (7 pp., supplied by the project
owner; cited below as [Add]).*

**Scope.** This note fixes a single convention table for the constants that the last, analytic
step of DRR consumes. It reconciles three sources against [Add]:
- the paper (`zhou_arithmetic_cohomology.tex`, §7.3–7.4: Quillen convention, F.03, R.06);
- the Lean DRR assembly on `main` (`RequestProject/DRR/ArithmeticDRRIsometry_Lemma2–7.lean`);
- the Jorgenson constant/sign files on `main` (`RequestProject/Archimedean/DeligneConstant_Lemma1–4.lean`,
  `WentworthConstants*.lean`, `WentworthReconciliation*.lean`).

No Lean file is changed by this note. Items marked **(action)** are proposed changes.

Throughout, $L := \log 2\pi$ and $\zeta' := \zeta'(-1)$.

---

## 0. Decision (project owner, 27 October 2026): Faltings' Noether normalization

All DRR and Jorgenson statements are to be aligned with the normalization of Faltings' Noether
formula, for compatibility with `codex/faltings-branch`. That branch pins the following:

| Ingredient | Faltings normalization | Where pinned on `codex/faltings-branch` |
|---|---|---|
| Metric on $\lambda(\omega) = \det H^0(\omega)$ | Faltings' $L^2$ metric $\lVert\alpha\rVert^2 = \tfrac i2\int\alpha\wedge\bar\alpha$ (no Quillen factor) | `Archimedean/M5DeltaDefect.lean` ("decision A": $L^2$ metric on $\lambda$, no Quillen metric) |
| Metric on $\langle\omega,\omega\rangle$ | Arakelov metric | same file |
| Discriminant | $O(\Delta)$ with canonical section of norm 1 | `DRR/Noether/*` |
| $\delta$ | $\delta_F$ := archimedean norm defect of the Mumford isomorphism $\mu:\lambda^{12}\simeq\langle\omega,\omega\rangle\otimes O(\Delta)$. That it equals Faltings' $\delta$ is a single named input (Faltings 1984; Moret-Bailly 1989) | `M5DeltaDefect.lean` |
| Constant | $-4g\log 2\pi$ per embedding: $12\,\widehat{\deg}\,\lambda(\omega) = \bar\omega^2 + \sum_\sigma\delta_F(X_\sigma) + \deg\Delta - 4g\,d\log 2\pi$ | `DRR/ArithmeticDRRIsometry_Lemma5.lean` (`noether_shape_of_isometry`, `rhsDegree = W + Dthick − 4g·log 2π`); the same file is on `main` |

**Consequences.**

1. **The DRR target statement is Noether's formula in this form**, with no $\zeta'(-1)$ in the
   constant. F.03/R.06 in the paper are currently stated with the Quillen metric in the
   Freixas–Pippich/BGS normalization and the constant $C(g)$. They must either be restated in
   Faltings' normalization, or derived from it as a corollary via the conversions below.
   **(action, paper)**
2. **Deligne's constant $a(g)$ only enters through the Quillen-to-Faltings comparison.**
   - Use Wentworth's normalization for it: Arakelov metric, $\square = 2\bar\partial^*\bar\partial$,
     no $1/2\pi$ in $L^2$, canonical metric $\tfrac i2\int\omega\wedge\bar\omega$. In this
     normalization [Add] proves Prop. 3.3, $a_W(g) + c_g + 4(g+1)L = 0$, directly against
     Faltings' $\delta$ (proof of Prop. 3.3, via eq. (2): $\delta = c_g - 6\log(\lambda(M)\det\operatorname{Im}\Omega)$).
   - Its canonical-bundle metric coincides with Faltings' $L^2$ metric. That is item (iii) of
     [Add] §4, the point where BGS differ by a factor 2.
   - So `NormalizationConstants.ofWentworth` is the right constructor. The BGS value $\tilde a(g)$
     is needed only to compare with the paper's present F.03.
3. **The current DRR total is already Faltings-normalized.** The assembled Quillen-to-Faltings
   defect of `totalDefect_constants` with `ofWentworth` is
   $$a_W(g) + c_g + 4L = -4gL,$$
   which is Noether's constant. What is wrong is the *justification* of the $4L$ (§3.1), not the
   number.

The rest of this note is read under this decision. Where §2 below recommended the BGS
convention, that recommendation is superseded.

---

## 1. What [Add] fixes

| Item | Statement in [Add] | Already in Lean on `main` |
|---|---|---|
| Wentworth's constants | $c_g = (1-g)c_0 + g c_1$, with $c_1 = -8L$ and $c_0 = -24\zeta' + 1 - 6L - 2\log 2$ (eq. (3)) | `wC0`, `wC1`, `wCg`; `wc_c0`, `wc_c1`, `wc_cg` |
| Definition of $a(g)$ (Def. 3.2) | $-\tfrac{a(g)}{4} = \log T(\chi\otimes\Delta) + \tfrac12\log\lambda(M) - \log\lVert\vartheta\rVert^2(\chi)$, where $T = \operatorname{Det}^*\square$ uses Wentworth's Dolbeault Laplacian, $\lambda(M) = \operatorname{Det}^*\Delta_M/(A(M)\det\operatorname{Im}\Omega)$, and $M$ carries the Arakelov metric | definition not formalized; only the resulting numbers |
| Prop. 3.3 | $a(g) + c_g + 4(g+1)L = 0$ for $g \ge 1$. The printed "$4\pi(g+1)$" has a stray $\pi$: the last line of the proof and Remark 3.4 both give $4(g+1)$ | `prop33_corrected`, `wc_sum_relation` |
| Eq. (19) | $a(g) = (1-g)a(0)$, with $a(0) = 24\zeta' - 1 + 2\log 2 + 2L$ | `deligneA0`, `deligneAg`, `wentworthDeligneA0` |
| Jorgenson | "agrees with [Jorgenson, Thms 3.13, 6.3] … difference in sign", so $a_J = -a_W$ | `jorgensonA0`, `jorgenson_neg_deligne` |
| Gillet–Soulé, BGS normalization (eq. (20) and §4) | $\tilde a(g) = (1-g)(24\zeta' - 1) = a(g) - 2(1-g)\log 2 - 2(1-g)L$ | `gilletSouleAg`, `gillet_soule_reconciliation` |
| The three BGS differences (§4) | (i) $\square_{\mathrm{BGS}} = \tfrac12\square$; (ii) a factor $1/2\pi$ in the $L^2$ norms; (iii) the canonical-bundle metric is twice BGS's | `WentworthReconciliation_Lemma1/2` (as named Props) |
| Retraction of [W08, Rem. 1.6] | "I incorrectly implied that the two constants were slightly different. In fact, they agree exactly." | **not reflected** (§3.1) |

Below, $a_W$ is the addendum/Wentworth sign, $a_J = -a_W$ is Jorgenson's sign, and $\tilde a$ is
the Gillet–Soulé value in BGS normalization.

## 2. The convention table to adopt

| Quantity | Paper (F.03, R.06) | DRR Lean (`ofWentworth`) | Jorgenson paper and branch | [Add] |
|---|---|---|---|---|
| Dolbeault Laplacian | $\Delta_{\bar\partial}$ as in Freixas–Pippich §4.2.1 (BGS: $\bar\partial^*\bar\partial$) | not specified (`lamQuillen` is opaque) | $\Delta_d = 2\Delta_{\bar\partial}$; scalar Laplace–Beltrami $\Delta$ | $\square = 2\square_{\mathrm{BGS}}$ |
| $L^2$ norm | FP/BGS: carries $1/2\pi$ (to verify in FP) | not specified | not specified | no $1/2\pi$ |
| Quillen norm | $\lVert\cdot\rVert_Q = (\det{}'\Delta_{\bar\partial})^{-1/2}\lVert\cdot\rVert_{L^2}$ | `lamQuillen` | $H_Q$ (a metric, i.e. a squared norm) | $T(L) = \operatorname{Det}^*\square_L$ |
| Universal constant | $\log C(g) = (2g-2)\bigl(\zeta'(-1)/\zeta(-1) + \tfrac12\bigr) = (1-g)(24\zeta' - 1) = \tilde a(g)$, using $\zeta(-1) = -\tfrac1{12}$ | $a_W(g)$ (`wc_ag`) | $a_J(g) = -a_W(g)$ | $a_W(g)$ |
| Relation between conventions | — | $\tilde a = a_W - 2(1-g)(\log 2 + L)$ | $a_J = -a_W$ | §4 |

**Finding.** The paper and the Lean DRR use different normalizations for the same universal
constant:
- F.03 uses $C(g)$, i.e. $\tilde a(g)$, the BGS/Freixas–Pippich value;
- `MetrizedDRRInput` built by `NormalizationConstants.ofWentworth` uses $a_W(g)$.

By [Add] §4 these differ by $2(1-g)(\log 2 + L)$. Both can be correct only if `lamQuillen` is
the *Wentworth-normalized* Quillen line. That means:
- $\square = 2\bar\partial^*\bar\partial$;
- no $1/2\pi$ in $L^2$;
- canonical metric twice BGS's.

The paper's eq. (`quillen-metric`), by contrast, declares the Freixas–Pippich (BGS) convention.

**(action; superseded by §0)** Keep `ofWentworth`. State, in the type or documentation of
`lamQuillen`, that it is the Wentworth-normalized Quillen metric, whose canonical-bundle metric
is Faltings' $L^2$ metric. Express the end statement in Faltings' Noether form (§0).
- The BGS constant $\tilde a(g) = \log C(g)$ is used only to translate the paper's present F.03,
  via `gillet_soule_reconciliation` and `bgs_shift_sum`.
- Earlier drafts of this note recommended BGS throughout. That is withdrawn.

## 3. Points where the existing Lean contradicts or misuses [Add]

### 3.1 The `4·log(2π)` shift rests on a retracted remark

The Lean currently says:
- `NormalizationConstants.shift_2pi = 4 log 2π`, and
  `MetrizedDRRInput.faltingsCorrection_cg : faltingsCorrection = c_g + shift_2pi`;
- `shift_reconciliation` (`ArithmeticDRRIsometry_Lemma7`) justifies `shift_2pi` as
  `boseA0 − jorgensonA0`;
- `boseA0 := c_0 − c_1` is labelled "Wentworth 2008, Remark 1.5 [sic]"
  (`bose_a0_eq_c0_sub_c1`). Here `c_0, c_1` are the coefficients in $c_g = (1-g)c_0 + g c_1$.

[Add] retracts exactly this: [W08, Rem. 1.6] "incorrectly implied" a constant different from
Jorgenson's, and in fact the two "agree exactly". So `boseA0` is **not** a value of Deligne's
constant in any convention. A difference involving it cannot justify a metric correction.

What [Add] does give is the following. Prop. 3.3, together with
$c_g = c_1 + (1-g)(c_0 - c_1)$, yields
$$
a_W(g) = (1-g)\bigl(4L - (c_0 - c_1)\bigr).
$$
The $4L$ is therefore an artefact of expressing $a_W$ through $c_0 - c_1$, not a
Faltings-versus-Arakelov metric shift.

There is a numerical coincidence worth recording. With the current fields and `ofWentworth`,
the total Quillen-to-Faltings defect is
$$
a_W(g) + c_g + 4L = -4(g+1)L + 4L = -4gL .
$$
This is the constant $-4g\log 2\pi$ of the Faltings–Moret-Bailly Noether formula, and it does not
depend on $\zeta'(-1)$. So the *assembled* number may well be right, but for a reason the Lean
does not record.

**(action)**
1. Under the decision of §0, restate the target so that the $4L$ is not a free field. The
   composite Quillen-to-Faltings defect equals $-4gL$, i.e. Noether's constant as pinned in
   `noether_shape_of_isometry`. This follows from:
   - `DeligneUniversalComparison` (= $a_W(g)$);
   - the Arakelov-to-Faltings correction derived from Faltings' metric and eq. (2) of [Add],
     $\delta(M) = c_g - 6\log(\lambda(M)\det\operatorname{Im}\Omega)$;
   - Prop. 3.3.

   It should not come from `bose_a0_vs_jorgenson`.
2. Mark `boseA0`, `bose_a0_vs_jorgenson`, `conv_bose_*` and `shift_reconciliation` as recording
   a retracted claim. Remove them from any consumer path.
   - The same retracted "Remark 1.5: $a_0 = c_0 - c_1$" is also recorded on `codex/faltings-branch`
     (`Archimedean/ConstantLedger.lean`, `Remark15`). Flag it there too, so that the two branches
     do not agree on a wrong lemma.

### 3.2 The sign of (9.1) is not a free choice

The existing record is:
- Jorgenson's printed (9.1) has $+2r\,a(g)$;
- `DeligneQuillenData.quillen_id` uses $-2r\,a$;
- Definition 9.1 and Theorem 9.3 (`rrAdjust`, `thm93_first`) use Jorgenson's $a_J$ with a `+` sign.

These were flagged as an unresolved sign in `CHECKED_SQUARE_SPECTRAL_INTEGRATION_20261012.md`
and `DELIGNE_CONVENTION_TRANSPORT_20261012.md`.

Reading with [Add]: [Add] defines Deligne's constant in Deligne's/Wentworth's sign (Def. 3.2).
Before quoting [Jorgenson, Thm 1.2] it notes that "there is a different sign convention".
If the $a(g)$ in Jorgenson's (9.1), which quotes Deligne's Quillen-metric computation [D, p. 175],
is Deligne's $a_W$, then in Jorgenson's sign
$$
+2r\,a_W = -2r\,a_J ,
$$
which is exactly `quillen_id` with `a := a_J`. Under this reading:
- Theorem 9.2 closes ($-2r + 2 = 2(1-r)$, `riemann_roch_exact_isometry`);
- Definition 9.1 and Theorem 9.3 keep Jorgenson's sign.

The opposite reading ($+2r\,a_J$) makes Theorem 9.2 false for every $r \ne 0$. So the Lean sign
is the only consistent one, and the printed (9.1) mixes Deligne's sign with Jorgenson's.

**Status:** a consistent reading, supported by [Add], but not verified against [D, p. 175].
**(action)** Record in `DeligneQuillenData` that `a` is $a_J$ and that (9.1) is Deligne's
statement in Deligne's sign. Check [D, p. 175] once.

### 3.3 $\zeta'(-1)$ is a free real number

Everywhere ($\zeta d$, `zetaPrimeNegOne`) the value $\zeta'(-1)$ is an unconstrained real, so
every identity above is an identity of affine functions of a parameter.

**(action, small, Lean)** Define
$$
\zeta d := \operatorname{Re}\bigl(\operatorname{deriv}\,\texttt{riemannZeta}\,(-1)\bigr)
$$
and prove
$$
\log C(g) = \texttt{gilletSouleAg}\;\zeta d\;g ,
$$
from Mathlib's $\zeta(-1) = -\tfrac1{12}$ (`riemannZeta_neg_nat_eq_bernoulli`). This turns F.03's
formula for $C(g)$ into a statement about Mathlib's $\zeta$. It is the only place $\zeta(-1)$
enters.

### 3.4 Scaling the Jorgenson branch's checked torus determinant

The branch's checked endpoint `originalEllipticScalarDeterminant_eq_eta` gives
$\operatorname{Det}^*\Delta = b^2|\eta(\tau)|^4$ for the spectrum $4\pi^2 b^{-2}|m\tau - n|^2$,
i.e. the flat torus $\mathbb C/(\mathbb Z + \tau\mathbb Z)$ of area $b = \operatorname{Im}\tau$.

[Add] assumes the Arakelov metric, which for $g = 1$ is the flat metric of area 1.
- By [Add] Lemma 4.1 for the scalar Laplacian, with $\zeta_\Delta(0) = -1$ at $g = 1$, rescaling to
  area 1 multiplies $\Delta$ by $b$ and the determinant by $b^{-1}$. This gives
  $\operatorname{Det}^*\Delta_{\mathrm{Ar}} = b|\eta|^4 = \lVert\eta\rVert^4$, which is Jorgenson's
  $c_{\Delta,\mathrm{fl}} = \log\lVert\eta\rVert^4$ in (8.3).
- Hence $\lambda(M) = \operatorname{Det}^*\Delta/(A\det\operatorname{Im}\Omega) = |\eta(\tau)|^4$.

**(action, small, Lean)** Prove the rescaling $\operatorname{Det}^*(c\Delta) = c^{\zeta(0)}\operatorname{Det}^*\Delta$
for the branch's spectral zeta, together with $\zeta(0) = -1$ at $g = 1$. Without this, the
checked determinant is not yet in the convention of [Add] or the paper.

### 3.5 The constants still live in two places

`deligneA0`/`wentworthDeligneA0` and `jorgensonA0`/`wentworthJorgensonA0` are duplicated
across `WentworthConstants_Defs` and `DeligneConstant_Lemma1`. The branch reports note
further copies on the Jorgenson branch.

**(action)** Keep one definition per convention (the `Wentworth` namespace). Have every
consumer, including Jorgenson-branch producers, import it.

## 4. Consequence for the Jorgenson work plan

1. **Phase A (genus-one spectral side) is unaffected.** Add the rescaling lemma of §3.4 so that
   its output is in the Arakelov normalization of [Add].
2. **Prop. 3.3 of [Add] gives a second route to $a(g)$ for $g \ge 1$, given $c_g$.** It uses only
   Faltings' insertion method ([W12, Thm 1.2] plus Faltings' definition of $\delta$), not
   Jorgenson's genus-two degeneration (Thms 3.11–3.13). The analytic content moves to the value
   $c_g = (1-g)c_0 + g c_1$ of [W08, Thm 1.3]. Whether that proof is cheaper to formalize than
   the degeneration route must be checked before Phase D is committed to.
3. **The convention is now decided (§0: Faltings' normalization, with Wentworth's normalization
   for $a(g)$).**
   - Before any producer for `DeligneUniversalComparison` is written, §3.1 must be repaired.
   - Jorgenson's Theorems 7.3/7.4 (Faltings $\delta$ and Faltings-versus-Quillen norms) become the
     Jorgenson results that the Faltings branch consumes directly. Their 2π factors must be
     converted into the §0 table: $\Delta_d = 2\Delta_{\bar\partial}$, $\Delta^c = \Delta/2\pi$,
     and $\det{}^*$ with zero modes dropped.
4. **Do not derive `a1_eq_zero` from the genus law.** $a(1) = 0$ is immediate from
   $a(g) = (1-g)a(0)$, but in Jorgenson's proof it is an *input* (Thm 8.2). Using it as output
   would be circular.

## References

- [Add] R. A. Wentworth, *Addendum to "Gluing formulas for determinants of Dolbeault Laplacians on
  Riemann surfaces"*, preprint (copy supplied by the project owner).
- [W08] R. A. Wentworth, *Precise constants in bosonization formulas on Riemann surfaces I*,
  Comm. Math. Phys. 282 (2008).
- [W12] R. A. Wentworth, *Gluing formulas for determinants of Dolbeault Laplacians on Riemann
  surfaces*, Comm. Anal. Geom. 20 (2012).
- [J] J. Jorgenson, *Degenerating hyperbolic Riemann surfaces and an evaluation of the constant in
  Deligne's arithmetic Riemann–Roch theorem* (manuscript; 2019 version used in the repository).
- [D] P. Deligne, *Le déterminant de la cohomologie* (1987).
- [GS] H. Gillet, C. Soulé, *Analytic torsion and the arithmetic Todd genus*, Topology 30 (1991).
- [FP] G. Freixas i Montplet, A.-M. von Pippich, cited in the paper for F.03, §4.2.1, (4.3).
