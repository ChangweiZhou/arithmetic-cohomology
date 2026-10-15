module

public import RequestProject.Faltings.Calculus.ZetaFunctions_Lemma2b
public import RequestProject.Faltings.Calculus.ZetaFunctions_Lemma1b
public import Mathlib.Tactic.Linarith

/-!
# Faltings "Calculus on Arithmetic Surfaces" §8 — assembly: Theorem 9

§8, pp. 423–424. Application to a covering `φ : X' → X` of degree `m`,
genera `g'`, `g` with `g' − 1 > m·(g − 1)`. `L` on `X` has degree `r`,
`L' = φ^*L` on `X'` has degree `rm`. For `d' ≥ 2g'`, `d > 2g`:

**THEOREM 9.** a) Irreducible `E'` of degree `d' ≥ 2g'` linearly equivalent
to fixed `D`, with `[E' : φ(E')] > 1`, have density zero.
b) Irreducible `E` of degree `d ≥ 2g'` on `X` with some `E'`, `φ(E') = E`
and `[E' : E] < m`, have Dirichlet density zero.

(a) is the larger-domain argument on a proper algebraic subvariety;
(b) is domination by `ζ(L', d, s/μ)` plus a numerical contradiction.
The domination and subvariety estimates are named; the density
conclusions and the numerical contradiction are proved.
-/

noncomputable section

namespace ArithCoh.Faltings.Calculus

open Filter Topology

variable {Zs : ZetaSeries}

/-- Theorem 9(a) data (named): the divisors `E'` with `[E' : φ(E')] > 1`
    form a sub-series converging on a strictly larger domain — the paper:
    "the corresponding part in the sum for the zeta-function converges in
    a larger domain than the whole sum". -/
public structure Theorem9aData (A : ZetaAnalytic Zs) where
  sub : SubSeries A
  vanish : LargerDomainVanishing A sub

/-- Theorem 9(a), formal part: density zero. -/
public theorem theorem9a {A : ZetaAnalytic Zs} (D : Theorem9aData A) :
    D.sub.density = 0 :=
  density_zero_of_larger_domain D.sub D.vanish

/-- The numerical heart of Theorem 9(b): the density requirement
    `m·(d+1−g) ≤ μ·(d+1−g')` contradicts `g'−1 > m·(g−1)`.
    Proved in small robust steps. -/
public theorem covering_numerical (m μ d g g' _r : ℝ)
    (hm : 1 ≤ m) (_hμ1 : 1 ≤ μ) (hμm : μ ≤ m) (hg : 1 < g)
    (hd : 2 * g' ≤ d)
    (hgenus : g' - 1 > m * (g - 1))
    (hdensity : m * (d + 1 - g) ≤ μ * (d + 1 - g')) :
    False := by
  have hg' : 1 < g' := by nlinarith [hgenus, hm, hg]
  have hpos : (0:ℝ) ≤ d + 1 - g' := by linarith [hd, hg']
  have hle : μ * (d + 1 - g') ≤ m * (d + 1 - g') :=
    mul_le_mul_of_nonneg_right hμm hpos
  have h1 : m * (d + 1 - g) ≤ m * (d + 1 - g') := le_trans hdensity hle
  have hmpos : (0:ℝ) < m := by linarith [hm]
  have h2 : d + 1 - g ≤ d + 1 - g' := by
    by_contra hcon
    push_neg at hcon
    have hlt := mul_lt_mul_of_pos_left hcon hmpos
    linarith [h1]
  have h3 : g' ≤ g := by linarith [h2]
  have h4 : g < g' := by nlinarith [hgenus, hm, hg]
  linarith [h3, h4]

/-- Theorem 9(b) data (named): the covering, the domination of the `E`-sum
    by `ζ(L', d, s/μ)`, and the contrapositive "positive density requires
    `m·(d+1−g) ≤ μ·(d+1−g')`" from comparing abscissae. -/
public structure Theorem9bData (A : ZetaAnalytic Zs) where
  m : ℝ
  μ : ℝ
  d : ℝ
  g : ℝ
  g' : ℝ
  r : ℝ
  sub : SubSeries A
  dense_requires : sub.density ≠ 0 → m * (d + 1 - g) ≤ μ * (d + 1 - g')
  hm : 1 ≤ m
  hμ1 : 1 ≤ μ
  hμm : μ ≤ m
  hg : 1 < g
  hd : 2 * g' ≤ d
  hgenus : g' - 1 > m * (g - 1)

/-- Theorem 9(b): density zero. The domination is named; the numerical
    contradiction is proved. -/
public theorem theorem9b {A : ZetaAnalytic Zs} (D : Theorem9bData A) :
    D.sub.density = 0 := by
  by_contra hne
  have hle := D.dense_requires hne
  exact covering_numerical D.m D.μ D.d D.g D.g' D.r
    D.hm D.hμ1 D.hμm D.hg D.hd D.hgenus hle

-- Remark (p. 424): the behaviour in (b) differs from curves over finite
-- fields or number fields — recorded as a comment, no formal content.

end ArithCoh.Faltings.Calculus
