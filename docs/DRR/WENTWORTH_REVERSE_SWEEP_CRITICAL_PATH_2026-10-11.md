# Wentworth W08 reverse sweep — source-matched critical path

**Date:** 2026-10-11.  
**Branch:** `codex/wentworth-reverse-sweep`, forked from forward Wentworth `04823bfdaee15b65451300ab710174ac638142cf`.  
**Source:** Wentworth, *Precise Constants in Bosonization Formulas on Riemann Surfaces. I*, CMP 282 (2008), Theorem 1.3, Proposition 5.1, Lemma 5.2, equations (5.4)–(5.8), Proposition 2.5, Corollary 3.6. The author PDF: https://math.umd.edu/~raw/papers/bose.pdf

## Work produced — reverse direction only

1. `WentworthReverseGenus.lean`: a distinct `actualC : ℕ → ℝ` is *not* defined by the desired formula. The named genus recurrence, formal genus-zero extrapolation, and genus-one anchor imply `actualC g = wCg ζd g`. An earlier theorem derives the separating recurrence by uniqueness of limits from equation (1.1), the positive-sign delta degeneration of Theorem 1.7, and Proposition 5.1.
2. `WentworthReverseProposition51.lean`: proves the exact numerical identity
   `-log C_disk - 1 + log 2 = -c0/6`
   and the conditional implication of Proposition 5.1 from four independent data streams: BFK/Proposition 2.5 factorization *with a vanishing log defect*, the disk determinant square, the jump determinant ratio, and the full anomaly. The sign on the **subtracted** jump log is deliberate.
3. `WentworthReverseAnomaly.lean`: decomposes Lemma 5.2 into its four separate original formulas: curvature (5.4), gradient (5.6), geodesic curvature (5.7), and outward normal derivative (5.8). The first three logarithmic coefficients sum to `A_Q - 1/3`; the two normal constants sum to `-1`. The lemma-level limit is derived from the four actual asymptotic premises.
4. `WentworthReverseAssembly.lean`: composes (5.4)/(5.6)/(5.7)/(5.8), BFK, jump, disk, (1.1), and delta degeneration into the separating genus recurrence, with the exponents `A_delta = 6 A_Q` proven algebraically rather than supplied as an independent assumption.

**Status:** All new files are uncompiled proof candidates. Lean/lake and the project's Mathlib cache are unavailable in this environment. No GitHub Actions run was requested; recursive axiom audits have **not** been performed. No declaration here should be reported as a certified proof or as Wentworth's full theorem.

## Critical path in reverse order

```
W08 Theorem 1.3
  <- separating recurrence + c1, formal c0 + genus-only (1.1)
    <- Theorem 1.7 and Proposition 5.1, exact A_delta = 6 A_Q
      <- Proposition 2.5 log-factorization + disk (Wb 28)
         + jump Corollary 3.6 + Lemma 5.2
        <- (BFK + small-disk comparison) + exterior DtN trace class
           + independent disk zeta/Bessel calculation
           + (5.4), (5.6), (5.7), (5.8) from Arakelov geometry
          <- Lemmas 4.9/4.18, Proposition 4.6,
             Polyakov–Alvarez formula (2.4), boundary normal/energy
```

### Sign and normalization checks

- W08 Theorem 1.7 is `delta(M_t) + (4 g+ g- / g) log|t| -> delta(M+) + delta(M-)`; the positive sign is essential.
- W08 Proposition 5.1 is `log Q(M_t) - (2 g+ g- / (3g)) log|t| -> log Q(M+) + log Q(M-) - c0/6`.
- W08 Proposition 2.5 is an **asymptotic limit**, not exact equality; the reverse statement includes the separate real log gluing defect tending to zero.
- The jump length/determinant factor appearing in Proposition 2.5 tends to **1/2**, so its *negative logarithm* contributes **+log 2**.
- Disk factor is the **square** of the Dirichlet disk determinant, not the closed-surface area-normalized Laplacian determinant.
- W08 (5.8) contributes **-1** to the total anomaly, not zero; this is critical to the constant ledger.
- The genus-zero value `c0` is a **formal extrapolation**. Equation (1.1) is used on actual genus >=1 surfaces, and the genus-only existence of `actualC` must be independently established. The `ζd` parameter is not yet identified with the genuine `ζ'(-1)` computation in a Lean analytic library.

### Leaf obligations remaining

| Leaf | Mathematical source | Status |
|---|---|---|
| P1 | Geometric existence of genuine genus-only constant and normalized Arakelov `δ` and `Q`; W08 (1.1) | Not constructed in reverse branch |
| P2 | W08 Theorem 1.7 for an actual separating plumbing family | Hypothesis only |
| P3 | BFK identity, gluing comparison, real logarithmic remainder `o(1)`; Prop 2.5 | Hypothesis only |
| P4 | Cor 3.6 jump ratio `1/2`, passage to log and zero mode | Forward agent still on actual exterior DtN/Fourier graph; reverse uses named limit |
| P5 | Wb (28) Dirichlet disk determinant | Hypothesis only |
| P6 | (5.4), (5.6), (5.7), (5.8), with Arakelov metric uniformity and boundary derivatives | Four separate limit hypotheses; exact algebra is recorded |
| P7 | Genus-one spectral anchor `c1 = -8 log(2π)` and genus-zero formal anchor | Hypotheses only |
| P8 | Lean source-matched imports, focused compilation and recursive standard-only axiom audit | Not run |

## Next reverse iteration

**Start from (5.8)**: obtain the exact normal derivative boundary contribution from `dA Δσ`, including the sign of the outward normal. In parallel, identify the small disk comparison/ratio inside Proposition 2.5 so the current `gluingDefect -> 0` leaf can be grounded in BFK and the stated Dirichlet disk metric normalization.

Do not rebuild the existing Fourier transfer, round-disk DtN, Green Hilbert or model inverse machinery. The forward agent is developing the geometric DtN/Robin estimates; only import those results when the actual geometric statement and normalization match the reverse leaf. Do not merge the two branches until that interface is source-verified.
