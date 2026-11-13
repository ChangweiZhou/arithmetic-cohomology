module

public import RequestProject.Faltings.Calculus.DivisorZetaCoverDensity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-!
# Faltings 1984, §8: finite residue-degree union in Theorem 9(b)

Faltings, *Calculus on arithmetic surfaces*, printed pp. 423–424.

The previous endpoint proves conditional zero density for one residue-field
degree μ with 1 ≤ μ and μ² < cover degree m. These are INTEGERS in the
geometric theorem, so only finitely many μ occur. This file makes the final
finite-union step explicit, without assuming the density-zero conclusion.

All earlier mathematical inputs remain visible:
* base Theorem 8 positive-pole bound;
* each covering series bounded at and to the right of the base pole/μ;
* termwise domination by the covering series at s/μ;
* geometric partition/majorization of the exceptional base subseries by
  the finitely many residue-field degrees.

This is a conditional analytic *arithmetic divisor series* result. The
actual divisors, pushforward, bounds, and comparison remain to be glued.
-/

set_option autoImplicit false
noncomputable section

namespace ArithCoh.Faltings.Calculus

/-- A finite sum of locally bounded exceptional contributions is locally
bounded, hence has zero relative Dirichlet density at a positive simple
pole of the base series. This is proved by a literal finite sum, not an
abstract assertion that 'finite unions preserve density zero'. -/
theorem divisorSeries_density_zero_of_finite_majorant
    {ι : Type*} (I : Finset ι)
    (Z E : ℝ → ℝ) (Epart : ι → ℝ → ℝ) (C : ι → ℝ)
    (σ ρ δ : ℝ)
    (hρ : 0 < ρ) (hδ : 0 < δ)
    (hC : ∀ i ∈ I, 0 ≤ C i)
    (hPole : ∀ s, σ < s → s < σ + δ → ρ ≤ (s - σ) * Z s)
    (hUnion : ∀ s, σ < s → s < σ + δ →
      0 ≤ E s ∧ E s ≤ I.sum (fun i => Epart i s))
    (hPart : ∀ i ∈ I, ∀ s, σ < s → s < σ + δ →
      Epart i s ≤ C i) :
    ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ, σ < s → s < σ + η →
        0 ≤ E s / Z s ∧ E s / Z s < ε := by
  have hCsum : 0 ≤ I.sum C := Finset.sum_nonneg hC
  apply divisorSeries_density_zero_of_pole_and_bounded
    Z E σ ρ (I.sum C) δ hρ hCsum hδ hPole
  intro s hs hsδ
  obtain ⟨hEpos, hEmajor⟩ := hUnion s hs hsδ
  have hParts :
      I.sum (fun i => Epart i s) ≤ I.sum C :=
    Finset.sum_le_sum (fun i hi => hPart i hi s hs hsδ)
  exact ⟨hEpos, hEmajor.trans hParts⟩

/-- Complete *conditional analytic reduction* of Theorem 9(b) for a
finite set of integer residue degrees μ.

The fixed-μ pole separation is genuinely proved using the weak
Riemann–Hurwitz inequality. Only the explicitly displayed base/cover
zeta estimates and geometric exceptional-divisor majorizations are
assumed. Supplying those hypotheses from original divisor data and
showing that I includes all 1 ≤ μ < √m remain external obligations. -/
theorem theorem9b_finiteResidueDegrees_conditional
    (I : Finset ℕ)
    (m d g gp r ρ δ : ℝ)
    (Z E : ℝ → ℝ) (Zcover Epart : ℕ → ℝ → ℝ)
    (C : ℕ → ℝ)
    (hm : 0 < m) (hd : 0 < d) (hg : 1 ≤ g)
    (hHurwitz : m * (g - 1) ≤ gp - 1) (hr : 0 < r)
    (hρ : 0 < ρ) (hδ : 0 < δ)
    (hDegrees : ∀ μ ∈ I, 1 ≤ (μ : ℝ) ∧ (μ : ℝ) * (μ : ℝ) < m)
    (hC : ∀ μ ∈ I, 0 ≤ C μ)
    (hPole : ∀ s, arithmeticDivisorBasePole d g r < s →
      s < arithmeticDivisorBasePole d g r + δ →
      ρ ≤ (s - arithmeticDivisorBasePole d g r) * Z s)
    (hCoverBound : ∀ μ ∈ I, ∀ t,
      arithmeticDivisorCoverPole m (μ : ℝ) d gp r < t →
      arithmeticDivisorBasePole d g r / (μ : ℝ) ≤ t →
      Zcover μ t ≤ C μ)
    (hPartMajor : ∀ μ ∈ I, ∀ s,
      arithmeticDivisorBasePole d g r < s →
      s < arithmeticDivisorBasePole d g r + δ →
      0 ≤ Epart μ s ∧ Epart μ s ≤ Zcover μ (s / (μ : ℝ)))
    (hUnion : ∀ s, arithmeticDivisorBasePole d g r < s →
      s < arithmeticDivisorBasePole d g r + δ →
      0 ≤ E s ∧ E s ≤ I.sum (fun μ => Epart μ s)) :
    ∀ ε : ℝ, 0 < ε →
      ∃ η : ℝ, 0 < η ∧ ∀ s : ℝ,
        arithmeticDivisorBasePole d g r < s →
        s < arithmeticDivisorBasePole d g r + η →
        0 ≤ E s / Z s ∧ E s / Z s < ε := by
  apply divisorSeries_density_zero_of_finite_majorant
    I Z E Epart C (arithmeticDivisorBasePole d g r) ρ δ
    hρ hδ hC hPole hUnion
  intro μ hμI s hs hsδ
  obtain ⟨hμ, hμsq⟩ := hDegrees μ hμI
  have hμpos : 0 < (μ : ℝ) := lt_of_lt_of_le zero_lt_one hμ
  have hgap := arithmeticDivisorCoverPole_separated
    m (μ : ℝ) d g gp r hm hμ hμsq hd hg hHurwitz hr
  have hcoverLt :
      arithmeticDivisorCoverPole m (μ : ℝ) d gp r < s / (μ : ℝ) := by
    apply (lt_div_iff₀ hμpos).2
    have ht := lt_trans hgap hs
    nlinarith
  have hbaseLe :
      arithmeticDivisorBasePole d g r / (μ : ℝ) ≤ s / (μ : ℝ) := by
    simpa only [div_eq_mul_inv] using
      (mul_le_mul_of_nonneg_right hs.le (inv_nonneg.mpr hμpos.le))
  exact ((hPartMajor μ hμI s hs hsδ).2).trans
    (hCoverBound μ hμI (s / (μ : ℝ)) hcoverLt hbaseLe)

end ArithCoh.Faltings.Calculus
