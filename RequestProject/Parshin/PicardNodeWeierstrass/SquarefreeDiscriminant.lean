import RequestProject.Parshin.PicardNodeWeierstrass.Completeness
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Squarefree.Basic

/-!
# Squarefree discriminant for the actual Picard completed-node quadratic

This is a concrete first step toward the normality of `SeriesNode s`
via its *already constructed* Weierstrass monic quadratic presentation.
No integrally closedness or normality instance for the node is assumed.
-/
set_option autoImplicit false
noncomputable section

namespace ArithCoh.Parshin.PicardNodeWeierstrass

open PowerSeries PicardInvariantNormalization2

variable {R : Type*} [CommRing R] [IsDomain R]

/-- If a square divides a power series, its root divides the formal
derivative. This is the exact Leibniz identity, with no characteristic
or unit assumptions. -/
lemma square_divisor_divides_derivative (g f : PowerSeries R)
    (h : g * g ∣ f) : g ∣ PowerSeries.derivativeFun f := by
  obtain ⟨q, hq⟩ := h
  refine ⟨(2 : PowerSeries R) * PowerSeries.derivativeFun g * q +
    g * PowerSeries.derivativeFun q, ?_⟩
  rw [hq]
  rw [PowerSeries.derivativeFun_mul, PowerSeries.derivativeFun_mul]
  simp only [smul_eq_mul]
  ring

/-- The formal derivative of W^2 - 4s is 2W. -/
lemma nodeDiscriminant_derivative (s : R) :
    PowerSeries.derivativeFun (nodeDiscriminant s) =
      (2 : PowerSeries R) * PowerSeries.X := by
  change (PowerSeries.derivative R) (nodeDiscriminant s) = _
  unfold nodeDiscriminant
  simp [PowerSeries.derivative_pow, PowerSeries.derivative_X]
  <;> ring

/-- The actual discriminant of the completed quadratic node is squarefree
over any domain with 2 invertible and s nonzero.

No restriction on the valuation/order of s and no assumption of a squarefree
coefficient s. In particular it covers thickness divisible by the residue
characteristic at every odd tame Picard collision. -/
theorem nodeDiscriminant_squarefree (s : R) (hs : s ≠ 0)
    (h2 : IsUnit (2 : R)) : Squarefree (nodeDiscriminant s) := by
  intro g hg
  have hgd : g ∣ PowerSeries.derivativeFun (nodeDiscriminant s) :=
    square_divisor_divides_derivative g _ hg
  rw [nodeDiscriminant_derivative] at hgd
  have htwo : IsUnit (2 : PowerSeries R) := by
    simpa only [map_ofNat] using h2.map (PowerSeries.C : R →+* PowerSeries R)
  obtain ⟨u, hu⟩ := htwo
  obtain ⟨v, hv⟩ := hgd
  have hX : g ∣ (PowerSeries.X : PowerSeries R) := by
    refine ⟨(↑u⁻¹ : PowerSeries R) * v, ?_⟩
    calc
      (PowerSeries.X : PowerSeries R) =
          (↑u⁻¹ : PowerSeries R) * ((↑u : PowerSeries R) * PowerSeries.X) := by
            simp [mul_assoc]
      _ = (↑u⁻¹ : PowerSeries R) * (g * v) := by
        congr 1
        simpa only [hu] using hv
      _ = g * ((↑u⁻¹ : PowerSeries R) * v) := by ring
  obtain ⟨q, hq⟩ := hX
  rcases (PowerSeries.X_irreducible (R := R)).isUnit_or_isUnit hq with hgunit | hqunit
  · exact hgunit
  · have hq0 : IsUnit (PowerSeries.constantCoeff q) :=
      PowerSeries.isUnit_iff_constantCoeff.mp hqunit
    have hg0 : PowerSeries.constantCoeff g = 0 := by
      have he := congrArg PowerSeries.constantCoeff hq
      have he' : PowerSeries.constantCoeff g * PowerSeries.constantCoeff q = 0 := by
        simpa only [PowerSeries.constantCoeff_X, map_mul] using he.symm
      exact (mul_eq_zero.mp he').resolve_right hq0.ne_zero
    have hgd0 : g ∣ nodeDiscriminant s := by
      obtain ⟨r, hr⟩ := hg
      refine ⟨g * r, ?_⟩
      rw [hr]
      ring
    obtain ⟨r, hr⟩ := hgd0
    have h4 : (4 : R) ≠ 0 := by
      have hu4 : IsUnit (4 : R) := by
        convert h2.mul h2 using 1 <;> ring
      exact hu4.ne_zero
    have hconst : -(4 * s) = (0 : R) := by
      have he := congrArg PowerSeries.constantCoeff hr
      simpa [nodeDiscriminant, hg0] using he
    exact False.elim ((mul_ne_zero h4 hs) (neg_eq_zero.mp hconst))

end ArithCoh.Parshin.PicardNodeWeierstrass
