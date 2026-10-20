import Iut.Concrete.LocalConstruct.Haar
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-!
# The actual scalar Haar modulus on Q_p

The determinant/normalized-volume passage in IUT III Remark3.9.5(vii),
Ob3-1--Ob3-3, needs the actual p-adic Haar modulus. The existing arithmetic
library computes it for multiplication by p. Here norm-one scalars preserve
the integral unit ball, and the p-adic valuation decomposes every nonzero
scalar into a norm-one unit times a power of p. This determines its modulus.

All fields, norms, automorphisms and measures below are the actual Q_p
objects. No pilot, region, or comparison inequality is posited as input.
-/

noncomputable section

namespace Iut.SourceFaithful.PadicScalarHaar

open MeasureTheory Iut.LocalConstruct
open scoped NNReal ENNReal

variable (p : ℕ) [Fact p.Prime]

/-- Actual multiplication by a nonzero p-adic scalar as an additive homeomorphism. -/
def scalarEquiv (a : ℚ_[p]ˣ) : ℚ_[p] ≃ₜ+ ℚ_[p] :=
  ((LinearEquiv.smulOfNeZero ℚ_[p] ℚ_[p] (a : ℚ_[p]) a.ne_zero).toContinuousLinearEquiv).toContinuousAddEquiv

@[simp] theorem scalarEquiv_apply (a : ℚ_[p]ˣ) (x : ℚ_[p]) :
    scalarEquiv p a x = (a : ℚ_[p]) * x := rfl

theorem scalarEquiv_one : scalarEquiv p 1 = ContinuousAddEquiv.refl _ := by
  ext x
  simp

theorem scalarEquiv_mul (a b : ℚ_[p]ˣ) :
    scalarEquiv p (a * b) = (scalarEquiv p b).trans (scalarEquiv p a) := by
  ext x
  simp [mul_assoc]

/-- The genuine Haar scaling character, restricted to multiplicative p-adic scalars. -/
def modulus : ℚ_[p]ˣ →* ℝ≥0 where
  toFun a := addEquivAddHaarChar (scalarEquiv p a)
  map_one' := by rw [scalarEquiv_one, addEquivAddHaarChar_refl]
  map_mul' a b := by
    rw [scalarEquiv_mul, addEquivAddHaarChar_trans, mul_comm]

variable {p}

private theorem ball_measure_ne_zero (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure] :
    μ (Metric.closedBall (0 : ℚ_[p]) 1) ≠ 0 :=
  ((IsUltrametricDist.isOpen_closedBall (0 : ℚ_[p]) one_ne_zero).measure_pos μ
    ⟨0, by simp⟩).ne'

private theorem ball_measure_ne_top (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure] :
    μ (Metric.closedBall (0 : ℚ_[p]) 1) ≠ ⊤ :=
  (isCompact_closedBall _ _).measure_lt_top.ne

/-- Norm-one p-adic scalars have Haar modulus one. -/
theorem modulus_eq_one_of_norm_one (a : ℚ_[p]ˣ) (ha : ‖(a : ℚ_[p])‖ = 1) :
    modulus p a = 1 := by
  let μ : Measure ℚ_[p] := Measure.addHaar
  have hpre : scalarEquiv p a ⁻¹' Metric.closedBall (0 : ℚ_[p]) 1 =
      Metric.closedBall 0 1 := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right,
      scalarEquiv_apply, norm_mul, ha, one_mul]
  have h := addEquivAddHaarChar_smul_preimage μ (scalarEquiv p a)
    (X := Metric.closedBall (0 : ℚ_[p]) 1)
  rw [hpre] at h
  have h' : (modulus p a : ENNReal) = 1 :=
    (ENNReal.mul_left_inj (ball_measure_ne_zero μ) (ball_measure_ne_top μ)).1
      (by simpa only [modulus, MonoidHom.coe_mk, OneHom.coe_mk,
        ENNReal.smul_def, smul_eq_mul, one_mul] using h)
  exact_mod_cast h'

/-- The actual scalar p. -/
def primeUnit (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ :=
  Units.mk0 p (padic_natCast_ne_zero p)

@[simp] theorem primeUnit_coe (p : ℕ) [Fact p.Prime] :
    ((primeUnit p : ℚ_[p]ˣ) : ℚ_[p]) = p := rfl

/-- Existing Haar computation for p fixes the scale of the full modulus. -/
theorem modulus_prime (p : ℕ) [Fact p.Prime] :
    modulus p (primeUnit p) = ‖(p : ℚ_[p])‖₊ := by
  let μ : Measure ℚ_[p] := Measure.addHaar
  have h := addEquivAddHaarChar_smul_preimage μ (scalarEquiv p (primeUnit p))
    (X := Metric.closedBall (0 : ℚ_[p]) 1)
  change (modulus p (primeUnit p) : ENNReal) *
    μ ((fun x : ℚ_[p] => (p : ℚ_[p]) * x) ⁻¹' Metric.closedBall 0 1) =
    μ (Metric.closedBall 0 1) at h
  rw [measure_preimage_mul_padic (p := p) μ measurableSet_closedBall] at h
  have h' : (modulus p (primeUnit p) : ENNReal) * (p : ENNReal) = 1 :=
    (ENNReal.mul_left_inj (ball_measure_ne_zero μ) (ball_measure_ne_top μ)).1
      (by simpa only [mul_assoc, one_mul] using h)
  have hreal := congrArg ENNReal.toReal h'
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_natCast,
    ENNReal.toReal_one] at hreal
  apply NNReal.coe_injective
  change (modulus p (primeUnit p) : ℝ) = ‖(p : ℚ_[p])‖
  rw [Padic.norm_p]
  exact eq_inv_of_mul_eq_one_left hreal

/-- The Haar modulus equals the actual p-adic norm, for every nonzero scalar. -/
theorem modulus_eq_nnnorm (a : ℚ_[p]ˣ) : modulus p a = ‖(a : ℚ_[p])‖₊ := by
  let n : ℤ := (a : ℚ_[p]).valuation
  let u : ℚ_[p]ˣ := a * primeUnit p ^ (-n)
  have hu : ‖(u : ℚ_[p])‖ = 1 := by
    dsimp [u]
    simp only [Units.val_zpow_eq_zpow_val, primeUnit_coe]
    rw [norm_mul, Padic.norm_eq_zpow_neg_valuation a.ne_zero, Padic.norm_p_zpow,
      neg_neg]
    change (p : ℝ) ^ (-n) * (p : ℝ) ^ n = 1
    rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ (by exact_mod_cast
      (Fact.out : p.Prime).ne_zero))]
  have ha : a = u * primeUnit p ^ n := by
    dsimp [u]
    rw [mul_assoc, zpow_neg, inv_mul_cancel, mul_one]
  calc
    modulus p a = modulus p u * modulus p (primeUnit p) ^ n := by
      rw [ha, map_mul, map_zpow]
    _ = ‖(p : ℚ_[p])‖₊ ^ n := by rw [modulus_eq_one_of_norm_one u hu,
      modulus_prime, one_mul]
    _ = ‖(a : ℚ_[p])‖₊ := by
      apply NNReal.coe_injective
      simp only [NNReal.coe_zpow, coe_nnnorm]
      rw [Padic.norm_p, inv_zpow, ← zpow_neg]
      exact (Padic.norm_eq_zpow_neg_valuation a.ne_zero).symm

/-- Exact scalar change of Haar measure, in the form used for diagonal matrices. -/
theorem nnnorm_mul_measure_preimage (μ : Measure ℚ_[p]) [μ.IsAddHaarMeasure]
    (a : ℚ_[p]ˣ) (S : Set ℚ_[p]) :
    (‖(a : ℚ_[p])‖₊ : ENNReal) * μ ((fun x => (a : ℚ_[p]) * x) ⁻¹' S) = μ S := by
  have h := addEquivAddHaarChar_smul_preimage μ (scalarEquiv p a) (X := S)
  change (modulus p a : ENNReal) * μ ((fun x => (a : ℚ_[p]) * x) ⁻¹' S) = μ S at h
  rwa [modulus_eq_nnnorm] at h

end Iut.SourceFaithful.PadicScalarHaar
