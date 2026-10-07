module

public import RequestProject.Parshin.PrymBoundaryAnalytic.RamifiedInterpolation
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Topology.Algebra.Polynomial

/-!
# Meromorphic germs of the two explicit squared interpolation sections

The functions below live on the complex coordinate line. Their pole/zero
orders are proved using Mathlib's actual meromorphic order, not supplied as
data. Global realization on a genus-two curve still requires construction of
the line bundle and its global sections; no such realization is claimed here.
-/

set_option autoImplicit false
@[expose] public section
noncomputable section

open Polynomial Filter Topology

namespace ArithCoh.Parshin.PrymBoundaryAnalytic

/-- A polynomial numerator divided by the two branch factors, interpreted as
an actual complex function with the field's totalized values at the poles. -/
def twoPointQuotient (p q : ℂ) (F : ℂ[X]) (z : ℂ) : ℂ :=
  F.eval z / ((z - p) * (z - q))

/-- The first slot of `twoPointPrincipalParts` is the actual punctured limit
of the quotient after multiplication by its local parameter. -/
theorem twoPointQuotient_leading_left (p q : ℂ) (hpq : p ≠ q) (F : ℂ[X]) :
    Tendsto (fun z : ℂ => (z - p) * twoPointQuotient p q F z)
      (𝓝[≠] p) (𝓝 (twoPointPrincipalParts p q F 0)) := by
  have hlim : Tendsto (fun z : ℂ => F.eval z / (z - q))
      (𝓝[≠] p) (𝓝 (F.eval p / (p - q))) := by
    have hf : ContinuousAt (fun z : ℂ => F.eval z) p := F.continuousAt
    have hd : ContinuousAt (fun z : ℂ => z - q) p := by fun_prop
    exact (hf.div hd (sub_ne_zero.mpr hpq)).tendsto.mono_left nhdsWithin_le_nhds
  have heq : (fun z : ℂ => (z - p) * twoPointQuotient p q F z) =ᶠ[𝓝[≠] p]
      (fun z : ℂ => F.eval z / (z - q)) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hzp : z - p ≠ 0 := sub_ne_zero.mpr hz
    simp only [twoPointQuotient, div_eq_mul_inv, mul_inv_rev]
    calc
      (z - p) * (F.eval z * ((z - q)⁻¹ * (z - p)⁻¹)) =
          (F.eval z * (z - q)⁻¹) * ((z - p) * (z - p)⁻¹) := by ring
      _ = F.eval z * (z - q)⁻¹ := by simp [hzp]
  simpa [twoPointPrincipalParts] using hlim.congr' heq.symm

/-- The second slot is likewise an actual punctured leading coefficient. -/
theorem twoPointQuotient_leading_right (p q : ℂ) (hpq : p ≠ q) (F : ℂ[X]) :
    Tendsto (fun z : ℂ => (z - q) * twoPointQuotient p q F z)
      (𝓝[≠] q) (𝓝 (twoPointPrincipalParts p q F 1)) := by
  have h := twoPointQuotient_leading_left q p hpq.symm F
  simpa [twoPointQuotient, twoPointPrincipalParts, mul_comm] using h

/-- Every pair of actual leading coefficients is realized by an explicit
linear combination of the two squares; no geometric evaluation rank is
assumed. This statement concerns the constructed affine functions. -/
theorem squared_quotient_prescribed_leading_coefficients
    (p q : ℂ) (hpq : p ≠ q) (v : Fin 2 → ℂ) :
    ∃ u : Fin 3 → ℂ,
      Tendsto (fun z : ℂ => (z - p) *
        twoPointQuotient p q (squaredNumerator p q u) z)
        (𝓝[≠] p) (𝓝 (v 0)) ∧
      Tendsto (fun z : ℂ => (z - q) *
        twoPointQuotient p q (squaredNumerator p q u) z)
        (𝓝[≠] q) (𝓝 (v 1)) := by
  refine ⟨squaredPrincipalPartLift p q v, ?_, ?_⟩
  · have h := twoPointQuotient_leading_left p q hpq
      (squaredNumerator p q (squaredPrincipalPartLift p q v))
    simpa only [squaredPrincipalPartLift_identity p q hpq] using h
  · have h := twoPointQuotient_leading_right p q hpq
      (squaredNumerator p q (squaredPrincipalPartLift p q v))
    simpa only [squaredPrincipalPartLift_identity p q hpq] using h

/-- The rational function obtained from the square of the first interpolation
section after cancellation of one branch factor. -/
def interpolatedPole (p q : ℂ) (z : ℂ) : ℂ :=
  ((z - q) / (p - q) ^ 2) / (z - p)

theorem interpolatedPole_meromorphicAt (p q x : ℂ) :
    MeromorphicAt (interpolatedPole p q) x := by
  have hnum : AnalyticAt ℂ (fun z : ℂ => (z - q) / (p - q) ^ 2) x := by
    fun_prop
  have hden : AnalyticAt ℂ (fun z : ℂ => z - p) x := by fun_prop
  exact hnum.meromorphicAt.div hden.meromorphicAt

/-- Identification with the actual square/branch-denominator quotient,
including the totalized values at the two branch points. -/
theorem interpolation_square_quotient (p q z : ℂ) (hpq : p ≠ q) :
    ((interpolationPolynomial p q).eval z) ^ 2 / ((z - p) * (z - q)) =
      interpolatedPole p q z := by
  by_cases hzp : z = p
  · subst z
    simp [interpolatedPole]
  by_cases hzq : z = q
  · subst z
    simp [interpolatedPole, interpolationPolynomial_eval_right]
  simp only [interpolationPolynomial, eval_mul, eval_C, eval_sub, eval_X]
  unfold interpolatedPole
  field_simp [sub_ne_zero.mpr hpq, sub_ne_zero.mpr hzp, sub_ne_zero.mpr hzq]

/-- The first squared section has an actual simple pole at `p`. -/
theorem interpolatedPole_order_left (p q : ℂ) (hpq : p ≠ q) :
    meromorphicOrderAt (interpolatedPole p q) p = (-1 : ℤ) := by
  apply (meromorphicOrderAt_eq_int_iff
    (interpolatedPole_meromorphicAt p q p)).2
  refine ⟨fun z : ℂ => (z - q) / (p - q) ^ 2, by fun_prop, ?_, ?_⟩
  · exact div_ne_zero (sub_ne_zero.mpr hpq) (pow_ne_zero 2 (sub_ne_zero.mpr hpq))
  · filter_upwards with z
    simp [interpolatedPole, div_eq_mul_inv, smul_eq_mul, mul_comm]

/-- At the other point the first squared section has a simple zero, so it
contributes no pole coefficient there. -/
theorem interpolatedPole_order_right (p q : ℂ) (hpq : p ≠ q) :
    meromorphicOrderAt (interpolatedPole p q) q = (1 : ℤ) := by
  apply (meromorphicOrderAt_eq_int_iff
    (interpolatedPole_meromorphicAt p q q)).2
  have hqp : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hpq0 : p - q ≠ 0 := sub_ne_zero.mpr hpq
  refine ⟨fun z : ℂ => ((p - q) ^ 2)⁻¹ / (z - p), ?_, ?_, ?_⟩
  · exact analyticAt_const.div (by fun_prop) hqp
  · exact div_ne_zero (inv_ne_zero (pow_ne_zero 2 hpq0)) hqp
  · filter_upwards with z
    simp [interpolatedPole, zpow_one, div_eq_mul_inv, smul_eq_mul, mul_assoc]

/-- Both pole directions are proved from the two constructed sections. -/
theorem complementary_square_orders (p q : ℂ) (hpq : p ≠ q) :
    meromorphicOrderAt (interpolatedPole p q) p = (-1 : ℤ) ∧
    meromorphicOrderAt (interpolatedPole p q) q = (1 : ℤ) ∧
    meromorphicOrderAt (interpolatedPole q p) p = (1 : ℤ) ∧
    meromorphicOrderAt (interpolatedPole q p) q = (-1 : ℤ) :=
  ⟨interpolatedPole_order_left p q hpq, interpolatedPole_order_right p q hpq,
    interpolatedPole_order_right q p hpq.symm,
    interpolatedPole_order_left q p hpq.symm⟩

/-- The mixed product cancels both branch factors away from the branch points
and is a constant germ, rather than a new principal-part direction. -/
theorem interpolation_mixed_quotient (p q z : ℂ) (hpq : p ≠ q)
    (hzp : z ≠ p) (hzq : z ≠ q) :
    ((interpolationPolynomial p q).eval z * (interpolationPolynomial q p).eval z) /
      ((z - p) * (z - q)) = -((p - q) ^ 2)⁻¹ := by
  simp only [interpolationPolynomial, eval_mul, eval_C, eval_sub, eval_X]
  field_simp [sub_ne_zero.mpr hpq, sub_ne_zero.mpr hpq.symm,
    sub_ne_zero.mpr hzp, sub_ne_zero.mpr hzq]
  ring

end ArithCoh.Parshin.PrymBoundaryAnalytic
