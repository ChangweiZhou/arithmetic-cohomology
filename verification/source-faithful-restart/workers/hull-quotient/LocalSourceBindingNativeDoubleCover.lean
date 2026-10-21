import LocalSourceBindingGermRoot
import ActualThetaKummerSourceTypes
import Iut.Anabelian.GenuineEtale

/-!
# The genuine native doubled isogeny cover on the original elliptic curve

The half-period T = ofUnit(z^ell) is a nonzero two-torsion point of the
ORIGINAL curve. The subgroup M' = M + <T> and level 2*level define a genuine
Orbicurve cover to the original local curve by [2]. This constructs its
actual finite-etale subgroup and its open pullback inside the supplied
original graph kernel. No square-root polynomial chart is required to be
etale where x-e is not a unit.

The rational branch uses tau^ell*z^j; its ell-th power is the literal
existing Udd_j = tau*z^(ell*j). Thus the branch retains the original
root, Gaussian label and fourth root, rather than silently replacing Udd.
The canonical graph identification and global EtTh root torsors remain
separate source comparisons; the constructed subgroup is not declared
canonical solely because it is an open doubled-cover subgroup.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Iut.SourceFaithful.LocalSourceBindingNativeDoubleCover

open NumberField Iut.Anabelian WeierstrassCurve
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes
open ActualOriginalThetaQEvaluationPoints ActualInitialThetaGaussianPilot
open ActualOriginalThetaQEvaluationAnalytic
attribute [local instance low] Classical.propDecidable

variable (h27 : AffOrbicurve.CanLift27.{0}) (D : Iut.SourceFaithful.ThetaData h27)
  (htwo : Iut.TwoTorsionRational D) (w : Index h27 D)
  (hw : w ∈ D.VBad) (hb : Iut.IsBadK D (D.V.sectFin w))
  (z : rootFiber D htwo (D.V.sectFin w))

abbrev OriginalPoint := (localCurve h27 D w).E.toAffine.Point

/-- The actual original half-period, with the SAME whole q-root choice. -/
def halfPeriodPoint : OriginalPoint h27 D w :=
  (localTate h27 D w hw).ofUnit (z.val^D.ℓ)

include hb in
theorem halfPeriod_square : (z.val^D.ℓ)^2 = (localTate h27 D w hw).t.q := by
  rw [← pow_mul, show D.ℓ*2 = 2*D.ℓ by omega]
  exact original_root_power h27 D htwo w hw hb z

include hb in
theorem two_halfPeriodPoint : 2 • halfPeriodPoint h27 D htwo w hw z = 0 := by
  rw [halfPeriodPoint, (localTate h27 D w hw).nsmul_ofUnit,
    halfPeriod_square h27 D htwo w hw hb z]
  exact (localTate h27 D w hw).ofUnit_eq_zero_of_mem (Subgroup.mem_zpowers _)

include hb in
theorem halfPeriodPoint_ne_zero : halfPeriodPoint h27 D htwo w hw z ≠ 0 := by
  intro hz
  obtain ⟨n, hn⟩ := ((localTate h27 D w hw).ofUnit_eq_zero_iff (z.val^D.ℓ)).mp hz
  have he : (localTate h27 D w hw).t.q ^ (n*2) =
      (localTate h27 D w hw).t.q ^ (1 : ℤ) := by
    rw [zpow_mul]
    simpa only [zpow_ofNat, zpow_one, pow_one, hn] using
      halfPeriod_square h27 D htwo w hw hb z
  have heNorm := congrArg (fun a : (K h27 D w)ˣ => ‖(a : K h27 D w)‖) he
  simp only [Units.val_zpow_eq_zpow_val, norm_zpow] at heNorm
  have hi := (zpow_right_injective₀ (localTate h27 D w hw).norm_q_pos
    (localTate h27 D w hw).norm_q_lt_one.ne) heNorm
  omega

/-- The doubled model uses the original M plus this ORIGINAL half-period. -/
def doubledM : AddSubgroup (OriginalPoint h27 D w) :=
  (localCurve h27 D w).M ⊔ AddSubgroup.zmultiples (halfPeriodPoint h27 D htwo w hw z)

include hb in
theorem doubledM_two_mem {P : OriginalPoint h27 D w}
    (hP : P ∈ doubledM h27 D htwo w hw z) : 2 • P ∈ (localCurve h27 D w).M := by
  obtain ⟨a, ha, b, hb', rfl⟩ := AddSubgroup.mem_sup.mp hP
  rw [nsmul_add]
  apply (localCurve h27 D w).M.add_mem ((localCurve h27 D w).M.nsmul_mem ha 2)
  obtain ⟨n, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hb'
  rw [smul_comm, two_halfPeriodPoint h27 D htwo w hw hb z, smul_zero]
  exact (localCurve h27 D w).M.zero_mem

/-- The SAME elliptic curve, with its actual doubled level and half-period quotient. -/
def doubledCurve : Orbicurve (K h27 D w) where
  E := (localCurve h27 D w).E
  level := 2 * (localCurve h27 D w).level
  M := doubledM h27 D htwo w hw z
  pm := (localCurve h27 D w).pm

include hb in
/-- A genuine isogeny cover; no desired pi1 or theta-value conclusion is an input. -/
def doubledCover : Orbicurve.Cover (doubledCurve h27 D htwo w hw z) (localCurve h27 D w) where
  E_eq := rfl
  n := 2
  n_pos := by decide
  mul := rfl
  M_le P hP := doubledM_two_mem h27 D htwo w hw hb z hP
  pm_le h := h

include hb in
/-- The actual map of original finite-etale fundamental groups. -/
def doubledEtaleMap : (doubledCurve h27 D htwo w hw z).genuinePi1 →* PiEtale h27 D w :=
  genuinePi1Cover (doubledCover h27 D htwo w hw hb z)

include hb in
theorem doubledEtaleMap_openEmbedding : Topology.IsOpenEmbedding
    (doubledEtaleMap h27 D htwo w hw hb z) :=
  genuinePi1Cover_isOpenEmbedding (doubledCover h27 D htwo w hw hb z)

include hb in
/-- The explicit doubled-cover subgroup inside the ORIGINAL graph kernel.
Its canonical EtTh identification is not assumed or asserted here. -/
def doubledGraphSubgroup (C : GraphCharacter h27 D w) : Subgroup (PiY h27 D w C) :=
  (doubledEtaleMap h27 D htwo w hw hb z).range.comap
    ((tempToEtale h27 D w).comp C.character.ker.subtype)

include hb in
theorem doubledGraphSubgroup_open (C : GraphCharacter h27 D w) :
    IsOpen (doubledGraphSubgroup h27 D htwo w hw hb z C : Set (PiY h27 D w C)) := by
  exact ((tempToEtale_continuous h27 D w).comp continuous_subtype_val).isOpen_preimage _
    (doubledEtaleMap_openEmbedding h27 D htwo w hw hb z).isOpen_range

/-- The scalar branch on the ORIGINAL E whose ell-power gives Udd_j. -/
def branchUnit (tau : (K h27 D w)ˣ) (j : ℕ) : (K h27 D w)ˣ := tau^D.ℓ * z.val^j

theorem branchUnit_square (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) :
    branchUnit h27 D htwo w z tau j ^ 2 = evaluationUnit h27 D htwo w z j := by
  rw [branchUnit, mul_pow, ← pow_mul, show D.ℓ*2 = 2*D.ℓ by omega,
    pow_mul, htau, (ell_odd h27 D).neg_pow]
  simp only [one_pow, neg_one_mul, evaluationUnit]
  rw [← pow_mul]
  congr 2
  omega

theorem branchUnit_ell (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) :
    branchUnit h27 D htwo w z tau j ^ D.ℓ = doubleUnit h27 D htwo w z tau j := by
  have hfour : tau^4 = 1 := by rw [show 4 = 2*2 by decide, pow_mul, htau]; simp
  obtain ⟨m, hm⟩ := ell_odd h27 D
  have hexp : D.ℓ*D.ℓ = 4*(m*m+m)+1 := by rw [hm]; ring
  have ht : (tau^D.ℓ)^D.ℓ = tau := by
    rw [← pow_mul, hexp, pow_add, pow_mul, hfour]
    simp
  rw [branchUnit, mul_pow, ht, doubleUnit, ← pow_mul]
  congr 2
  ring

/-- The genuine rational covering point of the SAME doubled model. -/
def branchPoint (tau : (K h27 D w)ˣ) (j : ℕ) : OriginalPoint h27 D w :=
  (localTate h27 D w hw).ofUnit (branchUnit h27 D htwo w z tau j)

theorem two_branchPoint (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) :
    2 • branchPoint h27 D htwo w hw z tau j = evaluationPoint h27 D htwo w hw z j := by
  rw [branchPoint, (localTate h27 D w hw).nsmul_ofUnit,
    branchUnit_square h27 D htwo w z tau htau j]
  rfl

theorem ell_branchPoint (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) :
    D.ℓ • branchPoint h27 D htwo w hw z tau j =
      (localTate h27 D w hw).ofUnit (doubleUnit h27 D htwo w z tau j) := by
  rw [branchPoint, (localTate h27 D w hw).nsmul_ofUnit,
    branchUnit_ell h27 D htwo w z tau htau j]

include hb in
/-- The constructed doubled-cover branch avoids its ACTUAL punctures. -/
theorem branchPoint_not_puncture (tau : (K h27 D w)ˣ) (htau : tau^2 = -1) (j : ℕ) :
    branchPoint h27 D htwo w hw z tau j ∉
      (doubledCurve h27 D htwo w hw z).torsion := by
  intro h
  have hh := AddSubgroup.torsionBy.nsmul_iff.mp h
  change (2*(localCurve h27 D w).level) • branchPoint h27 D htwo w hw z tau j = 0 at hh
  rw [local_level h27 D w hw, Nat.mul_comm 2 D.ℓ, mul_smul,
    two_branchPoint h27 D htwo w hw z tau htau j] at hh
  exact evaluationPoint_not_torsion h27 D htwo w hw hb z j
    (AddSubgroup.torsionBy.nsmul_iff.mpr hh)

end Iut.SourceFaithful.LocalSourceBindingNativeDoubleCover

#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleCover.halfPeriod_square
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleCover.two_halfPeriodPoint
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleCover.halfPeriodPoint_ne_zero
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleCover.doubledM_two_mem
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleCover.doubledCover
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleCover.doubledEtaleMap_openEmbedding
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleCover.doubledGraphSubgroup_open
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleCover.branchUnit_square
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleCover.branchUnit_ell
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleCover.two_branchPoint
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleCover.ell_branchPoint
#print axioms Iut.SourceFaithful.LocalSourceBindingNativeDoubleCover.branchPoint_not_puncture
