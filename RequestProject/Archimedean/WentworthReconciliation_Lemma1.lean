module

public import RequestProject.Archimedean.WentworthConstants

/-!
# Reconciliation lemma 1: Lemma 4.1 and the BGS normalization sources

Addendum §4 ("Comparison with the result of Gillet–Soulé"). Records the
determinant scaling law (Lemma 4.1) and the three normalization differences
— (21) the BGS Laplacian/determinant scalings, (ii) the `1/(2π)` in the BGS
L²-norms, (iii) the doubled canonical-bundle metric — as named analytic
hypotheses, and proves that Lemma 4.1 at `c = 1/2` is exactly the BGS
Laplacian factor (21).

Part of the divide-and-rule split of `WentworthReconciliation`; see the
assembly file for the combined statements. Imports worker 1's constant
definitions; never redefines them.
-/

public noncomputable section

namespace ArithCoh.Archimedean.Wentworth

/-- Addendum Lemma 4.1: scaling the hermitian metric by `c > 0` (`L̃ = c·L`)
scales the zeta-regularized determinant by
`Det* □_{L̃} = c^{(1−g)/3 + d/2 − h⁰(L)} · Det* □_L`.
The mechanism (the paper's proof) is: `ζ_{□_{L̃}}(s) = c^{−s}·ζ_{□_L}(s)`,
so `−ζ̃′(0) = log(c)·ζ(0) − ζ′(0)`, with the value
`ζ_{□_L}(0) = (1−g)/3 + d/2 − h⁰(L)` from [3, eq. (2.38)].
NAMED ANALYTIC HYPOTHESIS: the zeta-function scaling and the zeta-zero value
are spectral analysis, not constant algebra. -/
def laplaceDetScaling (g d : ℕ) (h0 : ℝ) (c detL detL' : ℝ) : Prop :=
  0 < c ∧ 0 < detL ∧ 0 < detL' ∧
  detL' = c ^ ((1/3) * (1 - (g : ℝ)) + (d : ℝ)/2 - h0) * detL

/-- Addendum §4, (21), first part: the BGS Dolbeault Laplacian is
`□_{L,BGS} = ∂̄_L^* ∂̄_L = (1/2)·□_L`. For `L` of degree `g−1` with
`h¹(L) = 0` (hence `h⁰(L) = 0` by Riemann–Roch), Lemma 4.1 gives
`Det □_{L,BGS} = 2^{−(g−1)/6} · Det □_L`.
NAMED ANALYTIC HYPOTHESIS. -/
def bgsNorm_laplacian (g : ℕ) (detL detL_BGS : ℝ) : Prop :=
  0 < detL ∧ 0 < detL_BGS ∧
  detL_BGS = (2 : ℝ) ^ ((-1/6) * ((g : ℝ) - 1)) * detL

/-- Addendum §4, (21), second part:
`Det* Δ_{M,BGS} = 2^{(g−1)/3 + 1} · Det* Δ_M`.
NAMED ANALYTIC HYPOTHESIS. -/
def bgsNorm_detstar (g : ℕ) (detS detS_BGS : ℝ) : Prop :=
  0 < detS ∧ 0 < detS_BGS ∧
  detS_BGS = (2 : ℝ) ^ ((1/3) * ((g : ℝ) - 1) + 1) * detS

/-- Addendum §4, (ii): following Deligne, BGS introduce a factor `1/(2π)`
into the L²-norms; this changes the Quillen metric by `(2π)^{−χ(L)}`
(`χ(L) = g−1` in the degree `g−1` case used in §4).
NAMED ANALYTIC HYPOTHESIS. -/
def bgsNorm_quillen (g : ℕ) (quillenRatio : ℝ) : Prop :=
  quillenRatio = (2 * Real.pi) ^ (-((g : ℝ) - 1))

/-- Addendum §4, (iii): the canonical-bundle metric used in the addendum is
twice BGS's, so `det Im Ω = 2^g · (det Im Ω)_BGS`.
NAMED ANALYTIC HYPOTHESIS. -/
def bgsNorm_canonical (g : ℕ) (dIO dIO_BGS : ℝ) : Prop :=
  0 < dIO ∧ 0 < dIO_BGS ∧ dIO = (2 : ℝ) ^ (g : ℝ) * dIO_BGS

/-- Lemma 4.1 at `c = 1/2` gives exactly the BGS Laplacian factor (21):
for `deg L = g−1` (so `(d:ℝ) = (g:ℝ)−1`) with `h⁰(L) = 0`, the scaling
exponent `(1/3)(1−g) + (g−1)/2` equals `−(g−1)/6`, and
`(1/2)^{−(g−1)/6} = 2^{−(g−1)/6}`. -/
theorem laplace_scaling_half_gives_21 (g : ℕ) (detL detL' : ℝ) (d : ℕ)
    (hd : (d : ℝ) = (g : ℝ) - 1)
    (h : laplaceDetScaling g d 0 (1/2) detL detL') :
    bgsNorm_laplacian g detL detL' := by
  obtain ⟨hc, hpos, hpos', hscale⟩ := h
  refine ⟨hpos, hpos', ?_⟩
  have hbase : ((1/2 : ℝ)) = (2 : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_one]
    norm_num
  rw [hd] at hscale
  simp only [sub_zero] at hscale
  rw [hbase, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at hscale
  have hexp : (-1 : ℝ)
      * ((1/3) * (1 - (g : ℝ)) + ((g : ℝ) - 1) / 2) = (-1/6) * ((g : ℝ) - 1) := by
    ring
  rw [hexp] at hscale
  exact hscale

end ArithCoh.Archimedean.Wentworth
