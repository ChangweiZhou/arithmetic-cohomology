import LocalSourceBindingNativeDoublePeriod
import LocalSourceBindingNativeDoubleIndex

/-!
# The actual two-coset kernel of the original quotient doubling map

This works with the SAME original Tate uniformization and actual subgroups.
The preimage of M under [2] has exactly two doubledM-cosets, represented
by zero and the original muMinus. No geometric degree or canonical RN/LN
identification is inferred without its original scheme comparison.
-/

noncomputable section
namespace Iut.SourceFaithful.LocalSourceBindingNativeDoubleKernel

open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open LocalSourceBindingNativeDoubleCover LocalSourceBindingNativeDoublePeriod
attribute [local instance low] Classical.propDecidable

private theorem pow_zpow_exchange {G : Type*} [CommGroup G] (a : G) (n : ℕ) (m : ℤ) :
    (a^m)^n = (a^n)^m := by
  calc
    (a^m)^n = (a^m)^(n : ℤ) := (zpow_natCast _ _).symm
    _ = a^(m*(n : ℤ)) := (zpow_mul _ _ _).symm
    _ = a^((n : ℤ)*m) := by rw [mul_comm]
    _ = (a^(n : ℤ))^m := zpow_mul _ _ _
    _ = (a^n)^m := by rw [zpow_natCast]

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D)
  (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))

/-- The actual point subgroup whose quotient by doubledM is the kernel
of [2] : E/doubledM -> E/M. -/
def doublingPreimage : AddSubgroup (OriginalPoint h27 D w) :=
  (localCurve h27 D w).M.comap (nsmulAddMonoidHom 2)

include hb in
private theorem mem_of_power_period (u : (K h27 D w)ˣ) (n : ℤ)
    (h : u^D.ℓ * doubledPeriod h27 D htwo w z ^ n = 1) :
    (localTate h27 D w hw).ofUnit u ∈ doubledM h27 D htwo w hw z := by
  apply (ofUnit_mem_doubledM_iff h27 D htwo w hw hb z u).mpr
  refine ⟨-n, ?_⟩
  rw [zpow_neg]
  exact mul_eq_one_iff_eq_inv.mp h

include hb in
/-- The original identity-component two-torsion point is the nontrivial
coset: the half-period extension does not already contain muMinus. -/
theorem muMinus_not_mem_doubledM :
    muMinus h27 D w hw ∉ doubledM h27 D htwo w hw z := by
  intro h
  obtain ⟨n, hn⟩ := (ofUnit_mem_doubledM_iff h27 D htwo w hw hb z (-1)).mp h
  have hodd : (-1 : (K h27 D w)ˣ)^D.ℓ = -1 := by
    simpa only [one_pow] using (ell_odd h27 D).neg_pow (1 : (K h27 D w)ˣ)
  rw [hodd] at hn
  have hq : ((localTate h27 D w hw).t.q^D.ℓ)^n = 1 := by
    rw [← doubledPeriod_square h27 D htwo w hw hb z]
    rw [← pow_zpow_exchange, ← hn]
    norm_num
  have hqz : (localTate h27 D w hw).t.q ^ ((D.ℓ : ℤ)*n) = 1 := by
    rw [zpow_mul, zpow_natCast]
    exact hq
  have heNorm := congrArg (fun a : (K h27 D w)ˣ => ‖(a : K h27 D w)‖) hqz
  simp only [Units.val_zpow_eq_zpow_val, norm_zpow, Units.val_one, norm_one] at heNorm
  have hpow : (D.ℓ : ℤ)*n = 0 :=
    zpow_right_injective₀ (localTate h27 D w hw).norm_q_pos
      (localTate h27 D w hw).norm_q_lt_one.ne (heNorm.trans (zpow_zero _).symm)
  have hell : (D.ℓ : ℤ) ≠ 0 := by exact_mod_cast D.prime.ℓ_prime.ne_zero
  have hn0 : n = 0 := (mul_eq_zero.mp hpow).resolve_left hell
  rw [hn0, zpow_zero] at hn
  have hfield := congrArg (fun a : (K h27 D w)ˣ => (a : K h27 D w)) hn
  norm_num at hfield

include hb in
/-- Every point in the ACTUAL preimage is in one of the two original
doubledM-cosets, proved through the original uniformization and period. -/
theorem doublingPreimage_two_cosets (P : OriginalPoint h27 D w)
    (hP : P ∈ doublingPreimage h27 D w) :
    P + muMinus h27 D w hw ∈ doubledM h27 D htwo w hw z ∨
      P ∈ doubledM h27 D htwo w hw z := by
  change 2 • P ∈ (localCurve h27 D w).M at hP
  obtain ⟨u, rfl⟩ := (localTate h27 D w hw).ofUnit_surjective P
  rw [(localTate h27 D w hw).nsmul_ofUnit, local_M h27 D w hw] at hP
  obtain ⟨v, hv, hvu⟩ := hP
  obtain ⟨n, hn⟩ := ((localTate h27 D w hw).ofUnit_eq_iff _ _).mp hvu.symm
  have hx : (u^D.ℓ * doubledPeriod h27 D htwo w z ^ n)^2 = 1 := by
    calc
      (u^D.ℓ * doubledPeriod h27 D htwo w z ^ n)^2 =
          ((localTate h27 D w hw).t.q ^ n)^D.ℓ * (u^2)^D.ℓ := by
        rw [mul_pow, pow_zpow_exchange,
          doubledPeriod_square h27 D htwo w hw hb z,
          ← pow_zpow_exchange]
        rw [← pow_mul, Nat.mul_comm D.ℓ 2, pow_mul, mul_comm]
      _ = ((localTate h27 D w hw).t.q ^ n * u^2)^D.ℓ := (mul_pow _ _ _).symm
      _ = v^D.ℓ := by rw [← hn]
      _ = 1 := hv
  have hxfield := congrArg (fun a : (K h27 D w)ˣ => (a : K h27 D w)) hx
  change ((u^D.ℓ * doubledPeriod h27 D htwo w z ^ n : (K h27 D w)ˣ) :
      K h27 D w)^2 = 1 at hxfield
  rcases sq_eq_one_iff.mp hxfield with hxpos | hxneg
  · right
    apply mem_of_power_period h27 D htwo w hw hb z u n
    exact Units.ext hxpos
  · left
    have hxn : u^D.ℓ * doubledPeriod h27 D htwo w z ^ n = -1 := Units.ext hxneg
    have hy : (-u)^D.ℓ * doubledPeriod h27 D htwo w z ^ n = 1 := by
      rw [(ell_odd h27 D).neg_pow, neg_mul, hxn, neg_neg]
    have hm := mem_of_power_period h27 D htwo w hw hb z (-u) n hy
    simpa only [muMinus, ← (localTate h27 D w hw).ofUnit_mul,
      mul_neg_one] using hm

include hb in
/-- Exact cardinal-two kernel certificate for quotient doubling on the
same original point groups, without a source subgroup-index premise. -/
theorem doubledM_relIndex_doublingPreimage :
    (doubledM h27 D htwo w hw z).relIndex (doublingPreimage h27 D w) = 2 := by
  apply AddSubgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
  refine ⟨muMinus h27 D w hw, ?_, muMinus_not_mem_doubledM h27 D htwo w hw hb z, ?_⟩
  · change 2 • muMinus h27 D w hw ∈ (localCurve h27 D w).M
    rw [two_muMinus h27 D w hw]
    exact (localCurve h27 D w).M.zero_mem
  · intro P hP
    exact doublingPreimage_two_cosets h27 D htwo w hw hb z P hP

end Iut.SourceFaithful.LocalSourceBindingNativeDoubleKernel

#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleKernel.muMinus_not_mem_doubledM
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleKernel.doublingPreimage_two_cosets
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleKernel.doubledM_relIndex_doublingPreimage
