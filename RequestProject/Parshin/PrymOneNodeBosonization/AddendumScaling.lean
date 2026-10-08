import RequestProject.Parshin.PrymSeparatingRR.Expansion
import RequestProject.Parshin.PrymTorsionBudget.Bosonization
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Operator and fixed-genus normalization changes in Wentworth's Addendum,
Lemma 4.1 and Section 4.

Differentiation of the local spectral-zeta scaling identity is proved here.
The actual Laplacians, meromorphic continuations, their local scaling
identity, and the heat-coefficient formula for zeta at zero are primitive
analytic inputs. No determinant scaling conclusion is an input.
The BGS constants are fixed operator/cohomology normalization changes,
not the anomaly for two parameter-dependent conformal metrics.
-/

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped BigOperators

namespace ArithCoh.Parshin.PrymOneNodeBosonization.AddendumScaling
open PrymArakelovSeparating PrymSeparatingRR PrymTorsionBudget

/-- Log of the positive zeta-regularized determinant, with zero modes
already omitted by the supplied continued spectral zeta function. -/
def spectralLogDet (zeta : ℂ → ℂ) : ℝ := -(deriv zeta 0).re

def spectralDet (zeta : ℂ → ℂ) : ℝ := Real.exp (spectralLogDet zeta)

/-- Differentiating the actual local continuation identity supplies the
scaled derivative. The determinant law is not assumed. -/
theorem scaled_zeta_hasDerivAt (c : ℝ) (zeta scaledZeta : ℂ → ℂ)
    (zetaDerivative : ℂ) (hDerivative : HasDerivAt zeta zetaDerivative 0)
    (hScale : scaledZeta =ᶠ[𝓝 (0 : ℂ)]
      fun s => Complex.exp (-(Real.log c : ℂ) * s) * zeta s) :
    HasDerivAt scaledZeta
      (zetaDerivative - (Real.log c : ℂ) * zeta 0) 0 := by
  have hExponential := ((hasDerivAt_id (0 : ℂ)).const_mul
    (-(Real.log c : ℂ))).cexp
  have hProduct := hExponential.mul hDerivative
  have hProduct' : HasDerivAt
      (fun s => Complex.exp (-(Real.log c : ℂ) * s) * zeta s)
      (zetaDerivative - (Real.log c : ℂ) * zeta 0) 0 := by
    convert hProduct using 1
    simp
    ring
  exact hProduct'.congr_of_eventuallyEq hScale

/-- Zeta scaling yields a logarithmic determinant identity directly. -/
theorem scaled_spectralLogDet (c : ℝ) (zeta scaledZeta : ℂ → ℂ)
    (zetaDerivative : ℂ) (hDerivative : HasDerivAt zeta zetaDerivative 0)
    (hScale : scaledZeta =ᶠ[𝓝 (0 : ℂ)]
      fun s => Complex.exp (-(Real.log c : ℂ) * s) * zeta s) :
    spectralLogDet scaledZeta = spectralLogDet zeta + Real.log c * (zeta 0).re := by
  rw [spectralLogDet, spectralLogDet,
    (scaled_zeta_hasDerivAt c zeta scaledZeta zetaDerivative hDerivative hScale).deriv,
    hDerivative.deriv]
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- Exponentiating the derivative calculation proves the determinant
power law for every positive operator scaling constant. -/
theorem scaled_spectralDet (c : ℝ) (hc : 0 < c) (zeta scaledZeta : ℂ → ℂ)
    (zetaDerivative : ℂ) (hDerivative : HasDerivAt zeta zetaDerivative 0)
    (hScale : scaledZeta =ᶠ[𝓝 (0 : ℂ)]
      fun s => Complex.exp (-(Real.log c : ℂ) * s) * zeta s) :
    spectralDet scaledZeta = c ^ (zeta 0).re * spectralDet zeta := by
  rw [spectralDet, scaled_spectralLogDet c zeta scaledZeta zetaDerivative
    hDerivative hScale, Real.exp_add, Real.rpow_def_of_pos hc]
  unfold spectralDet
  ring

/-- Fay's heat-coefficient expression is not proved by this definition. -/
def heatCoefficient (genus degree hZero : ℕ) : ℝ :=
  (1 - (genus : ℝ))/3 + (degree : ℝ)/2 - (hZero : ℝ)

/-- Wentworth Addendum Lemma 4.1, from local zeta continuation scaling,
differentiability and the separate heat-coefficient identity. -/
theorem addendum_determinant_power_law (c : ℝ) (hc : 0 < c)
    (genus degree hZero : ℕ) (zeta scaledZeta : ℂ → ℂ)
    (zetaDerivative : ℂ) (hDerivative : HasDerivAt zeta zetaDerivative 0)
    (hScale : scaledZeta =ᶠ[𝓝 (0 : ℂ)]
      fun s => Complex.exp (-(Real.log c : ℂ) * s) * zeta s)
    (hHeat : (zeta 0).re = heatCoefficient genus degree hZero) :
    spectralDet scaledZeta = c ^ (heatCoefficient genus degree hZero) * spectralDet zeta := by
  simpa only [hHeat] using scaled_spectralDet c hc zeta scaledZeta
    zetaDerivative hDerivative hScale

/-- The three genus-three heat coefficients follow from actual degree and
zero-mode counts once the heat-coefficient identity is supplied. -/
theorem genus_three_heat_coefficients :
    heatCoefficient 3 4 2 = -(2/3) ∧
    heatCoefficient 3 8 6 = -(8/3) ∧
    heatCoefficient 3 0 1 = -(5/3) := by
  norm_num [heatCoefficient]

/-- The nonspecial degree-g-minus-one case has zero-dimensional H0;
the geometry supplying this zero-mode count remains separate. -/
theorem degree_g_minus_one_heat (genus : ℕ) (hGenus : 1 ≤ genus) :
    heatCoefficient genus (genus-1) 0 = ((genus : ℝ)-1)/6 := by
  unfold heatCoefficient
  rw [Nat.cast_sub hGenus]
  simp only [Nat.cast_one, Nat.cast_zero, sub_zero]
  ring

theorem scalar_heat (genus : ℕ) :
    heatCoefficient genus 0 1 = -((genus : ℝ)-1)/3-1 := by
  unfold heatCoefficient
  simp only [Nat.cast_zero, Nat.cast_one, zero_div, add_zero]
  ring

/-- Logarithmic half-operator scaling for a supplied fixed heat coefficient. -/
theorem half_operator_log_shift (heat : ℝ) (zeta scaledZeta : ℂ → ℂ)
    (zetaDerivative : ℂ) (hDerivative : HasDerivAt zeta zetaDerivative 0)
    (hScale : scaledZeta =ᶠ[𝓝 (0 : ℂ)]
      fun s => Complex.exp (-(Real.log (1/2 : ℝ) : ℂ) * s) * zeta s)
    (hHeat : (zeta 0).re = heat) :
    spectralLogDet scaledZeta = spectralLogDet zeta - heat * Real.log 2 := by
  rw [scaled_spectralLogDet (1/2) zeta scaledZeta zetaDerivative hDerivative hScale,
    hHeat]
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [Real.log_one]
  ring

/-- Equation (21), first identity: the generic nonspecial degree-g-minus-one
log shift follows from the operator scaling and heat input. -/
theorem degree_g_minus_one_half_operator (genus : ℕ) (hGenus : 1 ≤ genus)
    (zeta scaledZeta : ℂ → ℂ) (zetaDerivative : ℂ)
    (hDerivative : HasDerivAt zeta zetaDerivative 0)
    (hScale : scaledZeta =ᶠ[𝓝 (0 : ℂ)]
      fun s => Complex.exp (-(Real.log (1/2 : ℝ) : ℂ) * s) * zeta s)
    (hHeat : (zeta 0).re = heatCoefficient genus (genus-1) 0) :
    spectralLogDet scaledZeta = spectralLogDet zeta -
      (((genus : ℝ)-1)/6) * Real.log 2 := by
  simpa only [degree_g_minus_one_heat genus hGenus] using
    half_operator_log_shift _ zeta scaledZeta zetaDerivative hDerivative hScale hHeat

/-- Equation (21), second identity: the scalar constant mode is retained. -/
theorem scalar_half_operator (genus : ℕ)
    (zeta scaledZeta : ℂ → ℂ) (zetaDerivative : ℂ)
    (hDerivative : HasDerivAt zeta zetaDerivative 0)
    (hScale : scaledZeta =ᶠ[𝓝 (0 : ℂ)]
      fun s => Complex.exp (-(Real.log (1/2 : ℝ) : ℂ) * s) * zeta s)
    (hHeat : (zeta 0).re = heatCoefficient genus 0 1) :
    spectralLogDet scaledZeta = spectralLogDet zeta +
      (((genus : ℝ)-1)/3+1) * Real.log 2 := by
  rw [half_operator_log_shift _ zeta scaledZeta zetaDerivative hDerivative hScale hHeat,
    scalar_heat]
  ring

/-- The BGS half-operator convention shifts each rank-two root determinant
by a fixed constant, deduced from the zeta identity. -/
theorem genus_three_root_half_operator (zeta scaledZeta : ℂ → ℂ)
    (zetaDerivative : ℂ) (hDerivative : HasDerivAt zeta zetaDerivative 0)
    (hScale : scaledZeta =ᶠ[𝓝 (0 : ℂ)]
      fun s => Complex.exp (-(Real.log (1/2 : ℝ) : ℂ) * s) * zeta s)
    (hHeat : (zeta 0).re = heatCoefficient 3 4 2) :
    spectralLogDet scaledZeta = spectralLogDet zeta + (2/3) * Real.log 2 := by
  rw [scaled_spectralLogDet (1/2) zeta scaledZeta zetaDerivative hDerivative hScale,
    hHeat, genus_three_heat_coefficients.1]
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [Real.log_one]
  ring

/-- The degree-eight target shifts differently from a degree-four root. -/
theorem genus_three_target_half_operator (zeta scaledZeta : ℂ → ℂ)
    (zetaDerivative : ℂ) (hDerivative : HasDerivAt zeta zetaDerivative 0)
    (hScale : scaledZeta =ᶠ[𝓝 (0 : ℂ)]
      fun s => Complex.exp (-(Real.log (1/2 : ℝ) : ℂ) * s) * zeta s)
    (hHeat : (zeta 0).re = heatCoefficient 3 8 6) :
    spectralLogDet scaledZeta = spectralLogDet zeta + (8/3) * Real.log 2 := by
  rw [scaled_spectralLogDet (1/2) zeta scaledZeta zetaDerivative hDerivative hScale,
    hHeat, genus_three_heat_coefficients.2.1]
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [Real.log_one]
  ring

/-- The normalized spectral packet converter now follows from individual
continued-zeta identities, rather than final determinant-shift hypotheses. -/
theorem genus_three_packet_half_operator
    (target scaledTarget : ℂ → ℂ) (roots scaledRoots : Fin 63 → ℂ → ℂ)
    (targetDerivative : ℂ) (rootDerivative : Fin 63 → ℂ)
    (hTarget : HasDerivAt target targetDerivative 0)
    (hRoots : ∀ i, HasDerivAt (roots i) (rootDerivative i) 0)
    (hTargetScale : scaledTarget =ᶠ[𝓝 (0 : ℂ)] fun s =>
      Complex.exp (-(Real.log (1/2 : ℝ) : ℂ) * s) * target s)
    (hRootScale : ∀ i, scaledRoots i =ᶠ[𝓝 (0 : ℂ)] fun s =>
      Complex.exp (-(Real.log (1/2 : ℝ) : ℂ) * s) * roots i s)
    (hTargetHeat : (target 0).re = heatCoefficient 3 8 6)
    (hRootHeat : ∀ i, (roots i 0).re = heatCoefficient 3 4 2) :
    spectralCombination (spectralLogDet scaledTarget) (fun i => spectralLogDet (scaledRoots i)) =
      spectralCombination (spectralLogDet target) (fun i => spectralLogDet (roots i)) +
        (2/3) * Real.log 2 := by
  have ht := genus_three_target_half_operator target scaledTarget targetDerivative
    hTarget hTargetScale hTargetHeat
  have hr := fun i => genus_three_root_half_operator (roots i) (scaledRoots i)
    (rootDerivative i) (hRoots i) (hRootScale i) (hRootHeat i)
  unfold spectralCombination
  rw [ht]
  simp_rw [hr]
  simp only [add_div, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The Riemann-zeta derivative value is a parameter; no evaluation of
zeta'(-1) or geometric Deligne normalization theorem is asserted here. -/
def wentworthDeligneConstant (genus : ℕ) (zetaPrimeMinusOne : ℝ) : ℝ :=
  (1 - (genus : ℝ)) *
    (24 * zetaPrimeMinusOne - 1 + 2 * Real.log 2 + 2 * Real.log (2 * Real.pi))

def bgsDeligneConstant (genus : ℕ) (zetaPrimeMinusOne : ℝ) : ℝ :=
  (1 - (genus : ℝ)) * (24 * zetaPrimeMinusOne - 1)

/-- The three fixed normalization corrections displayed in Section 4
convert Wentworth's constant to the BGS constant without changing slopes. -/
theorem bgs_deligne_constant_conversion (genus : ℕ) (zetaPrimeMinusOne : ℝ) :
    bgsDeligneConstant genus zetaPrimeMinusOne =
      wentworthDeligneConstant genus zetaPrimeMinusOne -
        2 * (1 - (genus : ℝ)) * Real.log 2 -
        2 * (1 - (genus : ℝ)) * Real.log (2 * Real.pi) := by
  unfold bgsDeligneConstant wentworthDeligneConstant
  ring

/-- The displayed three normalization contributions, when provided by the
operator, L2 and canonical-bundle metric identifications, give the BGS
conversion for actual constants. Their metric identifications are inputs. -/
theorem bgs_deligne_from_normalization_ledger (genus : ℕ) (wentworth bgs : ℝ)
    (hContributions : bgs/4 = wentworth/4 +
      (1/6) * ((genus : ℝ)-1) * Real.log 2 +
      (1/3) * ((genus : ℝ)-1) * Real.log 2 +
      (1/2) * ((genus : ℝ)-1) * Real.log (2 * Real.pi)) :
    bgs = wentworth - 2 * (1 - (genus : ℝ)) * Real.log 2 -
      2 * (1 - (genus : ℝ)) * Real.log (2 * Real.pi) := by
  linear_combination 4 * hContributions

theorem genus_three_bgs_deligne_conversion (zetaPrimeMinusOne : ℝ) :
    bgsDeligneConstant 3 zetaPrimeMinusOne =
      wentworthDeligneConstant 3 zetaPrimeMinusOne +
        4 * Real.log 2 + 4 * Real.log (2 * Real.pi) := by
  rw [bgs_deligne_constant_conversion]
  norm_num

/-- A fixed additive normalization leaves every linear/logarithmic profile
unchanged; this is not a parameter-dependent conformal-anomaly estimate. -/
theorem fixed_normalization_preserves_profile {X : Type*} {l : Filter X}
    {L f : X → ℝ} {a b : ℝ} (constant : ℝ)
    (hProfile : LogExpansion l L f a b) :
    LogExpansion l L (fun x => f x + constant) a b := by
  simpa using logExpansion_add hProfile (expansion_const l L constant)

/-- Constant operator scaling with fixed heat coefficient also leaves the
actual determinant profile unchanged, using local spectral inputs fiberwise. -/
theorem fixed_operator_scaling_preserves_profile {X : Type*} {l : Filter X}
    {L : X → ℝ} {a b : ℝ} (c heat : ℝ)
    (zeta scaledZeta : X → ℂ → ℂ) (zetaDerivative : X → ℂ)
    (hDerivative : ∀ x, HasDerivAt (zeta x) (zetaDerivative x) 0)
    (hScale : ∀ x, scaledZeta x =ᶠ[𝓝 (0 : ℂ)] fun s =>
      Complex.exp (-(Real.log c : ℂ) * s) * zeta x s)
    (hHeat : ∀ x, (zeta x 0).re = heat)
    (hProfile : LogExpansion l L (fun x => spectralLogDet (zeta x)) a b) :
    LogExpansion l L (fun x => spectralLogDet (scaledZeta x)) a b := by
  have h := fixed_normalization_preserves_profile (Real.log c * heat) hProfile
  apply expansion_congr h
  exact Eventually.of_forall (fun x => by
    dsimp only
    rw [scaled_spectralLogDet c (zeta x) (scaledZeta x) (zetaDerivative x)
      (hDerivative x) (hScale x), hHeat x])

end ArithCoh.Parshin.PrymOneNodeBosonization.AddendumScaling
