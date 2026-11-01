import RequestProject.Faltings.Calculus.DivisorZetaFiniteUnion
import Mathlib.Tactic

/-!
# Faltings 1984 pp.422-423: reducible divisors have no leading pole

The source bounds the reducible degree-d Dirichlet subseries by
  Σ_(j=1)^(d-1) ζ(L,j,s) ζ(L,d-j,s),
then says the right-hand side converges strictly before the leading
pole σ_d=(d+1-g)/r of ζ(L,d,s), provided d≥2g.

There are two independent pieces:
 (1) NUMERICAL: h⁰-max for every positive degree j<d is ≤d-g,
     using Clifford/low-degree bound and RR/high-degree bound;
     therefore all lower-degree abscissas are at most (d-g)/r,
     a strict 1/r gap below σ_d.
 (2) ANALYTIC: if each lower-degree series is locally bounded
     beyond its individual abscissa, their FINITE convolution
     remains bounded, hence has zero relative density against the
     main positive simple pole.

Both deductions are PROVED here from source-specific predecessor
estimates, not postulated as a 'reducible density zero' assumption.

OPEN geometric producers:
 - actual Clifford/Serre h⁰ estimates for the original generic curve;
 - the true divisor series at every smaller degree and its local bounds;
 - a divisor factorization proving the convolution MAJORANT,
   not merely declaring it true.
This module is kernel-verified: it builds cleanly with the
repository-pinned Lean toolchain, with no sorrys. The three OPEN
geometric producers above remain genuine mathematical obligations
external to this file; they are documented, not proved, here.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators

namespace ArithCoh.Faltings.Calculus

/-- The exact finite degree range for two positive summands d=j+(d-j). -/
def properDegreeSplits (d : ℕ) : Finset ℕ := Finset.Icc 1 (d-1)

theorem mem_properDegreeSplits_iff (d j : ℕ) :
    j ∈ properDegreeSplits d ↔ 1 ≤ j ∧ j < d := by
  simp only [properDegreeSplits, Finset.mem_Icc]
  omega

/-- The low-degree Clifford/Serre bound plus large-degree RR bound imply
every proper summand has h⁰-max <= d-g when d>=2g. Unlike a
monotonicity assertion across degrees, these hypotheses do not require
existence of rational divisors in every intermediate degree. -/
theorem h0max_proper_summand_bound
    (h0max : ℕ → ℕ) (d g j : ℕ)
    (hd : 2*g ≤ d)
    (hSmall : ∀ k, k < 2*g → h0max k ≤ g)
    (hLarge : ∀ k, 2*g ≤ k → h0max k ≤ k + 1 - g)
    (hj : j < d) :
    h0max j ≤ d - g := by
  by_cases hjSmall : j < 2*g
  · have hsmall := hSmall j hjSmall
    omega
  · have hjLarge : 2*g ≤ j := by omega
    have hlarge := hLarge j hjLarge
    omega

/-- Faltings's exact strict comparison between the subseries
abscissas and the full d-series leading pole, without assuming
the strict comparison as input. -/
theorem proper_summand_pole_strict_gap
    (h0max : ℕ → ℕ) (d g j : ℕ) (r : ℝ)
    (hd : 2*g ≤ d) (hr : 0 < r)
    (hSmall : ∀ k, k < 2*g → h0max k ≤ g)
    (hLarge : ∀ k, 2*g ≤ k → h0max k ≤ k + 1 - g)
    (hj : j < d) :
    (h0max j : ℝ) / r < arithmeticDivisorBasePole (d : ℝ) (g : ℝ) r := by
  have hBound := h0max_proper_summand_bound
    h0max d g j hd hSmall hLarge hj
  have hCastBound : (h0max j : ℝ) ≤ ((d-g : ℕ) : ℝ) := by
    exact_mod_cast hBound
  have hgLe : g ≤ d := by omega
  have hSub : ((d-g : ℕ) : ℝ) = (d : ℝ) - (g : ℝ) :=
    Nat.cast_sub hgLe
  have hStrict : (h0max j : ℝ) < (d : ℝ) + 1 - (g : ℝ) := by
    rw [hSub] at hCastBound
    linarith
  unfold arithmeticDivisorBasePole
  exact (div_lt_div_iff_of_pos_right hr).2 hStrict

/-- Conditional analytic COROLLARY: the reducible divisor series is
subcritical. The proof really bounds each PRODUCT and sums the
finitely many possible degrees. The pole and divisor convolution
inputs must later be instantiated by Theorem 8 and actual effective
divisor factorization. -/
theorem reducible_subseries_density_zero_of_convolution
    (d : ℕ) (Z Zreducible : ℝ → ℝ)
    (Zsmall : ℕ → ℝ → ℝ) (Csmall : ℕ → ℝ)
    (sigma rho delta : ℝ)
    (hrho : 0 < rho) (hdelta : 0 < delta)
    (hC : ∀ j, 0 ≤ Csmall j)
    (hPole : ∀ s, sigma < s → s < sigma + delta →
      rho ≤ (s - sigma) * Z s)
    (hSmall : ∀ j ∈ properDegreeSplits d,
      ∀ s, sigma < s → s < sigma + delta →
        0 ≤ Zsmall j s ∧ Zsmall j s ≤ Csmall j)
    (hComplement : ∀ j ∈ properDegreeSplits d,
      ∀ s, sigma < s → s < sigma + delta →
        0 ≤ Zsmall (d-j) s ∧
          Zsmall (d-j) s ≤ Csmall (d-j))
    (hConvolution : ∀ s, sigma < s → s < sigma + delta →
      0 ≤ Zreducible s ∧ Zreducible s ≤
        (properDegreeSplits d).sum
          (fun j => Zsmall j s * Zsmall (d-j) s)) :
    ∀ epsilon : ℝ, 0 < epsilon →
      ∃ eta : ℝ, 0 < eta ∧
        ∀ s : ℝ, sigma < s → s < sigma + eta →
          0 ≤ Zreducible s / Z s ∧ Zreducible s / Z s < epsilon := by
  apply divisorSeries_density_zero_of_finite_majorant
    (properDegreeSplits d) Z Zreducible
    (fun j s => Zsmall j s * Zsmall (d-j) s)
    (fun j => Csmall j * Csmall (d-j))
    sigma rho delta hrho hdelta
  · intro j _
    exact mul_nonneg (hC j) (hC (d-j))
  · exact hPole
  · exact hConvolution
  · intro j hj s hs hsδ
    obtain ⟨h0, h1⟩ := hSmall j hj s hs hsδ
    obtain ⟨h2, h3⟩ := hComplement j hj s hs hsδ
    exact mul_le_mul h1 h3 h2 (hC j)

end ArithCoh.Faltings.Calculus
