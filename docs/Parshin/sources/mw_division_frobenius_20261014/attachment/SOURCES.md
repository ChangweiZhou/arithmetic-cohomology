# Source and theorem provenance

## Live repository, read-only

Repository: ChangweiZhou/arithmetic-cohomology
Branch: codex/parshin-branch
Pinned head: 5363f202ecd89d80c015873873e1658f9ce5d504

- Head commit and its KummerStrictLoss implementation: actual untwisting,
  doubling, valuations, stable-ledger consumer and one-third chamber loss.
- docs/Parshin/PrymRothSlope/FORMALIZATION.md: earlier exponent-(2+epsilon)
  fixed-pencil approximation package. Read to avoid claiming Roth is a new
  project input. Its separate surface-BMY hypothesis is NOT used here.
- docs/Parshin/STRESS_MW_TWIST_2026-10-11.md: actual fixed genus-one parameter
  equations and explicit rational streams. Its earlier abc-based lower
  barrier and apparent exact ratio claims are NOT used.
- docs/Parshin/CYCLE_GEOMETRY_20261014.txt and the supplied continuation note:
  current boundary between concrete finite divisor and actual Ceresa/Poincare
  specialization, and the ordered-Prym sign descent.

## Supplied mathematical notes

- /mnt/data/kummer_global_budget_20261014/RESEARCH_NOTE.md, file ID
  file_000000004600820886ae61f519ae4e0b. Read in full through Files.
- Earlier continuation package, parshin_source_channel_and_seventeen_20261013:
  source/Prym equations, RM matrix, quotient to E, and the finite-field shadow.
  The present finite arithmetic code independently enumerates multiple rows;
  it does not call the old shadow code to manufacture its output.

## Primary external mathematical inputs

1. K. F. Roth, Rational approximations to algebraic numbers, Mathematika 2
   (1955), 1–20, corrigendum p.168. Used as an approximation theorem, not
   internally reproved or Lean-verified.
   https://doi.org/10.1112/S0025579300000644
2. D. Ridout, The p-adic generalization of the Thue–Siegel–Roth theorem,
   Mathematika 5 (1958), 40–48. Used for finitely many fixed nonarchimedean
   places, with rational approximants and algebraic fixed targets.
   https://doi.org/10.1112/S0025579300001339
3. J. H. Silverman, The Arithmetic of Elliptic Curves, height and integral-point
   chapters; and Advanced Topics in the Arithmetic of Elliptic Curves, local
   heights. The division amplification in the note is the classical elliptic
   Siegel argument, not a new general approximation theorem.
   Author pages:
   https://www.math.brown.edu/johsilve/AECHome.html
   https://www.math.brown.edu/johsilve/ATAECHome.html
4. R. de Jong, Asymptotic behavior of the Kawazumi–Zhang invariant for
   degenerating Riemann surfaces, arXiv:1207.2353, Theorem 1.1, quoting/proving
   the required separating Faltings-delta asymptotics. Coefficient is
   4g1g2/g for a separating node. No admissible self-intersection is substituted.
   https://arxiv.org/html/1207.2353
5. R. Wilms, New explicit formulas for Faltings' delta-invariant,
   arXiv:1605.00847, Corollary 1.2. Uniform genus-three lower bound, already
   retained in the preceding project note.
   https://arxiv.org/abs/1605.00847
6. J. Tate, Endomorphisms of Abelian Varieties over Finite Fields,
   Inventiones 2 (1966), 134–144. Used in interpreting the ordinary irreducible
   Frobenius field, not replaced by differential equality alone.
   https://eudml.org/doc/141848
7. J. Laga and A. Shnidman, Ceresa cycles of bielliptic Picard curves,
   arXiv:2312.12965, section 2.2: related Frobenius divisor method. Their special
   Picard-family height theorem is NOT applied to the present source family.
   https://arxiv.org/html/2312.12965v2
8. C. Ritzenthaler and M. Romagny, On the Prym variety of genus 3 covers of
   genus 1 curves, arXiv:1612.07033. Underlying allowable-Prym construction.
   The sign descent used in the finite test is tracked in the project note.
   https://arxiv.org/abs/1612.07033

## Not established in this package

No new field discriminant, no numerical full BMY score, no effective Roth
constant, no actual Ceresa specialization identity, no value of c, and no
new Lean build. The ordinary stable-family logarithmic local-growth argument
is paper-level geometry, explained in the note rather than asserted as a
formal algebraic consequence of the previous numerical ledger.
