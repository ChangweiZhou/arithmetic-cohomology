import LocalSourceBindingNativeDoubleCover

/-!
# The exact marked period of the SAME native doubled quotient

The old M is the image of mu_ell. Adding the original nonzero half-period
has the literal unit preimage described below. In the quotient coordinate
u^ell, its period is (z^ell)^ell, whose square is the original q^ell.
This retains the original period/root/coordinate direction. It does not
identify an independent period-q^2 chain or assert that Cover.n is a
sheet-count certificate.
-/
noncomputable section
set_option maxErrors 1
namespace Iut.SourceFaithful.LocalSourceBindingNativeDoublePeriod

open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open LocalSourceBindingNativeDoubleCover
attribute [local instance low] Classical.propDecidable

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D)
  (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))

private theorem ofUnit_zpow (u : (K h27 D w)ˣ) (n : ℤ) :
    (localTate h27 D w hw).ofUnit (u^n) = n • (localTate h27 D w hw).ofUnit u := by
  unfold Iut.TateStructure.ofUnit
  rw [← map_zsmul]
  rfl

private theorem pow_zpow_exchange {G : Type*} [CommGroup G] (a : G) (n : ℕ) (m : ℤ) :
    (a^m)^n = (a^n)^m := by
  calc
    (a^m)^n = (a^m)^(n : ℤ) := (zpow_natCast _ _).symm
    _ = a^(m*(n : ℤ)) := (zpow_mul _ _ _).symm
    _ = a^((n : ℤ)*m) := by rw [mul_comm]
    _ = (a^(n : ℤ))^m := zpow_mul _ _ _
    _ = (a^n)^m := by rw [zpow_natCast]

/-- The period in the SAME quotient coordinate u^ell. -/
def doubledPeriod : (K h27 D w)ˣ := (z.val^D.ℓ)^D.ℓ

include hb in
theorem doubledPeriod_square :
    doubledPeriod h27 D htwo w z ^ 2 = (localTate h27 D w hw).t.q^D.ℓ := by
  rw [doubledPeriod, ← pow_mul, Nat.mul_comm D.ℓ 2, pow_mul,
    halfPeriod_square h27 D htwo w hw hb z]

include hb in
/-- Exact preimage of the actual doubled subgroup under the ORIGINAL
Tate uniformization; no subgroup-containment or canonical-cover input. -/
theorem ofUnit_mem_doubledM_iff (u : (K h27 D w)ˣ) :
    (localTate h27 D w hw).ofUnit u ∈ doubledM h27 D htwo w hw z ↔
      ∃ n : ℤ, u^D.ℓ = doubledPeriod h27 D htwo w z ^ n := by
  constructor
  · intro hu
    obtain ⟨a, ha, b, hb', hab⟩ := AddSubgroup.mem_sup.mp hu
    rw [local_M h27 D w hw] at ha
    obtain ⟨v, hv, hva⟩ := ha
    obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb'
    have he : (localTate h27 D w hw).ofUnit u =
        (localTate h27 D w hw).ofUnit (v*(z.val^D.ℓ)^n) := by
      rw [(localTate h27 D w hw).ofUnit_mul, ofUnit_zpow, hva]
      exact hab.symm
    obtain ⟨m, hm⟩ := ((localTate h27 D w hw).ofUnit_eq_iff _ _).mp he
    have hu' : u = ((localTate h27 D w hw).t.q^m)⁻¹ * (v*(z.val^D.ℓ)^n) := by
      rw [hm]
      group
    have hq : (localTate h27 D w hw).t.q^m = (z.val^D.ℓ)^(2*m) := by
      rw [← halfPeriod_square h27 D htwo w hw hb z,
        ← zpow_natCast (z.val^D.ℓ) 2, ← zpow_mul]
      norm_num
    refine ⟨n-2*m, ?_⟩
    rw [hu', mul_pow, mul_pow, hv, one_mul, hq, inv_pow,
      pow_zpow_exchange, pow_zpow_exchange, doubledPeriod, ← zpow_neg, ← zpow_add]
    congr 1
    ring
  · rintro ⟨n, hn⟩
    let v : (K h27 D w)ˣ := u / (z.val^D.ℓ)^n
    have hv : v^D.ℓ = 1 := by
      dsimp only [v]
      rw [div_pow, hn, pow_zpow_exchange, doubledPeriod, div_self']
    have hm : (localTate h27 D w hw).ofUnit v ∈ (localCurve h27 D w).M := by
      rw [local_M h27 D w hw]
      exact ⟨v, hv, rfl⟩
    have he : (localTate h27 D w hw).ofUnit v +
        n • halfPeriodPoint h27 D htwo w hw z = (localTate h27 D w hw).ofUnit u := by
      rw [halfPeriodPoint, ← ofUnit_zpow, ← (localTate h27 D w hw).ofUnit_mul]
      congr 1
      dsimp only [v]
      exact div_mul_cancel _ _
    rw [← he]
    exact (doubledM h27 D htwo w hw z).add_mem
      (AddSubgroup.mem_sup_left hm)
      (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples_iff.mpr ⟨n, rfl⟩))

end Iut.SourceFaithful.LocalSourceBindingNativeDoublePeriod

#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoublePeriod.doubledPeriod_square
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoublePeriod.ofUnit_mem_doubledM_iff
