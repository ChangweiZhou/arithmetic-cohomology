import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardInvariantNormalization2
variable {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]

def nodeDiscriminant (s:R) : PowerSeries R := PowerSeries.X^2-PowerSeries.C (4*s)

/-- A concrete domain prerequisite for the monic quadratic obtained from T=U+V.
The actual discriminant is not a square in the formal-series ring. -/
theorem nodeDiscriminant_not_square (s:R) (hs:s ≠ 0)
    (hm:s ∈ IsLocalRing.maximalIdeal R) (hchar:(2:R) ≠ 0) :
    ¬∃ g:PowerSeries R, g^2=nodeDiscriminant s := by
  rintro ⟨g,hg⟩
  have h0 := congrArg (PowerSeries.coeff 0) hg
  have h1 := congrArg (PowerSeries.coeff 1) hg
  have h2 := congrArg (PowerSeries.coeff 2) hg
  norm_num [nodeDiscriminant,pow_two,PowerSeries.coeff_mul,
    PowerSeries.coeff_X,PowerSeries.coeff_C,Finset.Nat.antidiagonal_succ] at h0 h1 h2
  have h4 : (4:R) ≠ 0 := by
    have he : (4:R)=2*2 := by ring
    rw [he]
    exact mul_ne_zero hchar hchar
  have hn : PowerSeries.constantCoeff g ≠ 0 := by
    intro hh
    rw [hh,zero_mul] at h0
    exact (neg_ne_zero.mpr (mul_ne_zero h4 hs)) h0.symm
  have hmem : PowerSeries.constantCoeff g ∈ IsLocalRing.maximalIdeal R := by
    apply (inferInstance : (IsLocalRing.maximalIdeal R).IsPrime).mem_of_pow_mem 2
    rw [pow_two,h0]
    simpa only [neg_mul] using Ideal.mul_mem_left (IsLocalRing.maximalIdeal R) (-4) hm
  have hz1 : PowerSeries.coeff 1 g=0 := by
    have he : (2:R)*PowerSeries.constantCoeff g*PowerSeries.coeff 1 g=0 := by
      linear_combination h1
    exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero hchar hn)
  rw [hz1] at h2
  simp only [mul_zero,zero_mul,add_zero,zero_add] at h2
  have hb : (1:R) ∈ IsLocalRing.maximalIdeal R := by
    rw [←h2]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hmem) (Ideal.mul_mem_left _ _ hmem)
  exact (inferInstance : (IsLocalRing.maximalIdeal R).IsPrime).one_notMem hb

/-- The fraction-field obstruction is produced from power-series UFM/normality
for a principal coefficient domain, not supplied as a nonsquare hypothesis. -/
theorem nodeDiscriminant_fraction_not_square [IsPrincipalIdealRing R]
    (s:R) (hs:s ≠ 0) (hm:s ∈ IsLocalRing.maximalIdeal R) (hchar:(2:R) ≠ 0) :
    ¬∃ x:FractionRing (PowerSeries R),
      x^2=algebraMap (PowerSeries R) _ (nodeDiscriminant s) := by
  rintro ⟨x,hx⟩
  letI : IsIntegrallyClosed (PowerSeries R) := UniqueFactorizationMonoid.instIsIntegrallyClosed
  have hi : IsIntegral (PowerSeries R) (x^2) := by rw [hx]; exact isIntegral_algebraMap
  obtain ⟨g,hg⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (by decide : 0< (2:ℕ)) hi
  apply nodeDiscriminant_not_square s hs hm hchar
  refine ⟨g,?_⟩
  apply IsFractionRing.injective (PowerSeries R) (FractionRing (PowerSeries R))
  rw [map_pow,hg,hx]
end ArithCoh.Parshin.PicardInvariantNormalization2
