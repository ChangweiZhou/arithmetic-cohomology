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

**(action, recommended)** Use one convention end to end: **the paper's BGS/Freixas–Pippich
convention**, with constant $\tilde a(g) = \log C(g)$. Concretely:
- in `MetrizedDRRInput`, build `NC` from $\tilde a$ (`gilletSouleAg`) rather than from
  `ofWentworth`;
- import Wentworth/Jorgenson analytic results only through the explicit conversion (§4 of [Add],
  already `gillet_soule_reconciliation` and `bgs_shift_sum`).

The alternative is to keep `ofWentworth` and state, in the type of `lamQuillen`, that it is the
Wentworth-normalized Quillen metric. In that case R.06 needs the converted constant.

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
1. Replace the justification of `faltingsCorrection_cg`. The correct source is the definition of
   Faltings' metric on $\lambda(\omega)$ (Faltings 1984; Moret-Bailly), via the relation
   $\delta(M) = c_g - 6\log(\lambda(M)\det\operatorname{Im}\Omega)$ (eq. (2) of [Add]).
   It should not come from `bose_a0_vs_jorgenson`.
2. Mark `boseA0`, `bose_a0_vs_jorgenson`, `conv_bose_*` and `shift_reconciliation` as recording
   a retracted claim. Remove them from any consumer path.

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
3. **Before any producer for `DeligneUniversalComparison` is written, two things must happen:**
   - §2 must be decided (BGS or Wentworth);
   - §3.1 must be repaired.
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
