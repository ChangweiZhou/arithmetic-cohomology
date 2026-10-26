module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Faltings 1984, §8, Theorem 9(b): reverse conditional endpoint

Source: *Calculus on arithmetic surfaces*, pp. 423–424.

This is a REAL-AXIS, conditional Dirichlet-density consequence. It does not
construct arithmetic divisors or claim Theorems 8/9 unconditionally.

The printed Riemann–Hurwitz inequality is `g' - 1 ≥ m (g - 1)` (not strict).
For a residue-field degree μ with `μ² < m`, and d > 0, the strict gap
between the two divisor-Dirichlet-series poles is *proved*, even for an
unramified covering.

The remaining premises in the final theorem are clearly separate:
* the Theorem 8 positive leading-pole estimate for the BASE divisor series;
* a uniform bound for the COVER divisor series to the right of its own
  pole, evaluated only beyond the base pole divided by μ;
* the genuine finite-cover divisor-count/weight majorization from p. 424.

These are obligations, not theorem fields hidden behind a 'data' structure.
No spectral/heat zeta appears here.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

/-- In the stable degree range d ≥ 2g, the printed base abscissa is
(d+1-g)/deg(L), with r=deg(L). -/
def arithmeticDivisorBasePole (d g r : ℝ) : ℝ := (d + 1 - g) / r

/-- For lift degree μd and pullback polarization degree m r, this is
the printed cover abscissa. -/
def arithmeticDivisorCoverPole (m μ d gp r : ℝ) : ℝ :=
  (μ * d + 1 - gp) / (m * r)

/-- The exact strict inequality on p. 424 after cross-multiplication.
The `≥` in Riemann–Hurwitz suffices: strictness comes from
`μ² < m` and `d > 0`, including the unramified case. -/
theorem arithmeticDivisorCoverPole_cross_strict
    (m μ d g gp : ℝ)
    (hm : 0 < m) (hμ : 1 ≤ μ) (hμsq : μ * μ < m)
    (hd : 0 < d) (hg : 1 ≤ g)
    (hHurwitz : m * (g - 1) ≤ gp - 1) :
    μ * (μ * d + 1 - gp) < m * (d + 1 - g) := by
  have hgp : 0 ≤ gp - 1 :=
    le_trans (mul_nonneg hm.le (sub_nonneg.mpr hg)) hHurwitz
  have hfirst : 0 < (m - μ * μ) * d :=
    mul_pos (sub_pos.mpr hμsq) hd
  have hsecond : 0 ≤ (μ - 1) * (gp - 1) :=
    mul_nonneg (sub_nonneg.mpr hμ) hgp
  nlinarith [hfirst, hsecond, hHurwitz]

/-- Strict separation of original critical abscissas:
μ σ_cover < σ_base. This is the analytic numerical step of
Faltings's Theorem 9(b), not a hypothetical `g' > m(g-1)+1` result. -/
theorem arithmeticDivisorCoverPole_separated
    (m μ d g gp r : ℝ)
    (hm : 0 < m) (hμ : 1 ≤ μ) (hμsq : μ * μ < m)
    (hd : 0 < d) (hg : 1 ≤ g)
    (hHurwitz : m * (g - 1) ≤ gp - 1) (hr : 0 < r) :
    μ * arithmeticDivisorCoverPole m μ d gp r <
      arithmeticDivisorBasePole d g r := by
  have hlin := arithmeticDivisorCoverPole_cross_strict
    m μ d g gp hm hμ hμsq hd hg hHurwitz
  have hmr : 0 < m * r := mul_pos hm hr
  unfold arithmeticDivisorCoverPole arithmeticDivisorBasePole
  calc
    μ * ((μ * d + 1 - gp) / (m * r)) =
        (μ * (μ * d + 1 - gp)) / (m * r) := by ring
    _ < (d + 1 - g) / r := by
      apply (div_lt_div_iff₀ hmr hr).2
      calc
        (μ * (μ * d + 1 - gp)) * r <
            (m * (d + 1 - g)) * r :=
          mul_lt_mul_of_pos_right hlin hr
        _ = (d + 1 - g) * (m * r) := by ring

/-- An explicit epsilon-delta form of zero right-hand Dirichlet density.
A positive simple-pole lower estimate for Z, together with locally bounded
nonnegative exceptional series E, forces E/Z → 0 from the right.

This proves the consequence; the pole estimate and bound remain visible
hypotheses to be supplied by actual arithmetic divisor series. -/
theorem divisorSeries_density_zero_of_pole_and_bounded
    (Z E : ℝ → ℝ) (σ ρ C δ : ℝ)
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hPole : ∀ s, σ < s → s < σ + δ → ρ ≤ (s - σ) * Z s)
    (hExceptional : ∀ s, σ < s → s < σ + δ →
      0 ≤ E s ∧ E s ≤ C) :
    ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, σ < s → s < σ + η →
        0 ≤ E s / Z s ∧ E s / Z s < ε := by
  intro ε hε
  have hCp : 0 < C + 1 := by linarith
  have hηpos : 0 < min δ (ε * ρ / (C + 1)) :=
    lt_min hδ (div_pos (mul_pos hε hρ) hCp)
  refine ⟨min δ (ε * ρ / (C + 1)), hηpos, ?_⟩
  intro s hs hsη
  have hsδ : s < σ + δ := by
    have hmin := min_le_left δ (ε * ρ / (C + 1))
    linarith
  have hsp : 0 < s - σ := by linarith
  have hsmall : s - σ < ε * ρ / (C + 1) := by
    have hmin := min_le_right δ (ε * ρ / (C + 1))
    linarith
  have hbound : C * (s - σ) < ε * ρ := by
    have hh : (s - σ) * (C + 1) < ε * ρ :=
      (lt_div_iff₀ hCp).mp hsmall
    nlinarith
  obtain ⟨hEnonneg, hEbound⟩ := hExceptional s hs hsδ
  have hmain := hPole s hs hsδ
  have hZpos : 0 < Z s := by
    by_contra hn
    have hz : Z s ≤ 0 := le_of_not_gt hn
    have hnonneg : 0 ≤ (s - σ) * (-Z s) :=
      mul_nonneg hsp.le (neg_nonneg.mpr hz)
    nlinarith
  have hEprod : E s * (s - σ) ≤ C * (s - σ) :=
    mul_le_mul_of_nonneg_right hEbound hsp.le
  have hZprod : ε * ρ ≤ ε * ((s - σ) * Z s) :=
    mul_le_mul_of_nonneg_left hmain hε.le
  have hstrict : E s * (s - σ) < (ε * Z s) * (s - σ) := by
    nlinarith [hEprod, hZprod, hbound]
  have hratio : E s < ε * Z s :=
    (mul_lt_mul_iff_of_pos_right hsp).mp hstrict
  exact ⟨div_nonneg hEnonneg hZpos.le,
    (div_lt_iff₀ hZpos).2 hratio⟩

/-- Faltings §8, Theorem 9(b), reverse/conditional REAL-AXIS conclusion
for one fixed residue-field degree μ.

Z is the base *arithmetic divisor* series at degree d;
Zcover is the cover divisor series at degree μd;
E is the exceptional base subseries with a lift of residue degree μ.
The real Dirichlet density tends to zero at the base pole.

Theorem 8 must produce hPole and hCoverBound (the latter only AWAY
from the cover pole); the geometric pushforward/height counting must
produce hMajorize. No one of these is inferred from an abstract
intersection pairing. A finite union over admissible integer μ is
a subsequent §8 obligation. -/
theorem theorem9b_fixedResidueDegree_conditional
    (m μ d g gp r ρ C δ : ℝ)
    (Z Zcover E : ℝ → ℝ)
    (hm : 0 < m) (hμ : 1 ≤ μ) (hμsq : μ * μ < m)
    (hd : 0 < d) (hg : 1 ≤ g)
    (hHurwitz : m * (g - 1) ≤ gp - 1) (hr : 0 < r)
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hPole : ∀ s, arithmeticDivisorBasePole d g r < s →
      s < arithmeticDivisorBasePole d g r + δ →
      ρ ≤ (s - arithmeticDivisorBasePole d g r) * Z s)
    (hCoverBound : ∀ t,
      arithmeticDivisorCoverPole m μ d gp r < t →
      arithmeticDivisorBasePole d g r / μ ≤ t →
      Zcover t ≤ C)
    (hMajorize : ∀ s,
      arithmeticDivisorBasePole d g r < s →
      s < arithmeticDivisorBasePole d g r + δ →
      0 ≤ E s ∧ E s ≤ Zcover (s / μ)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ,
        arithmeticDivisorBasePole d g r < s →
        s < arithmeticDivisorBasePole d g r + η →
        0 ≤ E s / Z s ∧ E s / Z s < ε := by
  have hgap := arithmeticDivisorCoverPole_separated
    m μ d g gp r hm hμ hμsq hd hg hHurwitz hr
  have hμpos : 0 < μ := lt_of_lt_of_le zero_lt_one hμ
  apply divisorSeries_density_zero_of_pole_and_bounded
    Z E (arithmeticDivisorBasePole d g r) ρ C δ hρ hC hδ hPole
  intro s hs hsδ
  obtain ⟨hEpos, hEle⟩ := hMajorize s hs hsδ
  have hcoverLt : arithmeticDivisorCoverPole m μ d gp r < s / μ := by
    apply (lt_div_iff₀ hμpos).2
    have ht := lt_trans hgap hs
    nlinarith
  have hbaseLe : arithmeticDivisorBasePole d g r / μ ≤ s / μ := by
    simpa only [div_eq_mul_inv] using
      (mul_le_mul_of_nonneg_right hs.le (inv_nonneg.mpr hμpos.le))
  exact ⟨hEpos, hEle.trans (hCoverBound (s / μ) hcoverLt hbaseLe)⟩

end ArithCoh.Faltings.Calculus
