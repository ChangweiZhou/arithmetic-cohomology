import SourceThetaDataCarrier
import ActualThetaKummerSourceTypes
import ActualOriginalQDeterminantLocalization
import Iut.Cor312.ThetaData.TateFamilyGalois
import Iut.Anabelian.TateTorsion

/-!
# Original Tate preimages of the distinguished two-torsion evaluation point

IUTI Example4.4(i), IUTII Remark1.4.1 and2.5.1. These are ACTUAL points
of the original elliptic curve, transported to the original local X-underlined
via the genuine cover's E_eq. No arbitrary ring evaluation is called mu-minus.
The native integral-closure residue map and canonical EtTh class are not supplied
by merely constructing these points.
-/
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u
namespace Iut.SourceFaithful.ActualOriginalThetaQEvaluationPoints
open NumberField WeierstrassCurve Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualInitialThetaGaussianPilot
attribute [local instance low] Classical.propDecidable
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (htwo : Iut.TwoTorsionRational D) (w : Index h27 D) (hw : w ∈ D.VBad)
variable (hb : Iut.IsBadK D (D.V.sectFin w))

/-- Original selected completion, not a new copy of its field. -/
abbrev K := Iut.completionAt D.Kt (D.V.sectFin w)
/-- Genuine cover equality identifies the SAME underlying elliptic curve. -/
theorem originalCurve_eq : (localCurve h27 D w).E =
    Iut.curveKw D.E D.prime.torsionField (D.V.sectFin w) :=
  congrArg (WeierstrassCurve.map · (FinitePlace.embedding (D.V.sectFin w).maximalIdeal))
    D.orb.XKu_to_XK.E_eq
/-- The genuine localized curve retains its ellipticity instance. -/
instance localElliptic : (localCurve h27 D w).E.IsElliptic :=
  (localCurve h27 D w).isElliptic
/-- Original Tate structure, transported along that actual cover equality. -/
def originalTate : Iut.TateStructure (localCurve h27 D w).E :=
  (D.tate.S _ hb).congr (originalCurve_eq h27 D w).symm
/-- Transport along the genuine curve equality leaves the original parameter unchanged. -/
theorem originalTate_t : (originalTate h27 D w hb).t =
    (D.tate.S _ hb).t := by
  have ht : ∀ {W W' : WeierstrassCurve (K h27 D w)} (h : W=W') (S : Iut.TateStructure W),
      (S.congr h).t = S.t := by
    intro W W' h S
    subst h
    rfl
  exact ht _ _
/-- Existing local-theta-data Tate structure on the SAME literal local curve. -/
abbrev localTate : Iut.TateStructure (localCurve h27 D w).E := D.localData.tateX w hw

/-- Tate uniqueness identifies both parameters; no compatibility premise is added. -/
theorem tate_parameter : (localTate h27 D w hw).t = (originalTate h27 D w hb).t := by
  exact (originalTate h27 D w hb).t_eq (localTate h27 D w hw) (by norm_num)

include hb in
/-- All ORIGINAL 2ell root choices have the actual local-theta-data Tate power. -/
theorem original_root_power (z : rootFiber D htwo (D.V.sectFin w)) :
    z.val ^ (2 * D.ℓ) = (localTate h27 D w hw).t.q := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val,tate_parameter,originalTate_t]
  exact rootFiber_tate D htwo hb z.property

/-- The source's odd prime is retained explicitly. -/
theorem ell_odd : Odd D.ℓ :=
  D.prime.ℓ_prime.odd_of_ne_two (by
    change D.ℓ ≠ 2
    have h : 5 ≤ D.ℓ := D.prime.five_le
    omega)

/-- Actual order-two Tate point in the identity component (the unit -1). -/
def muMinus : (localCurve h27 D w).E.toAffine.Point :=
  (localTate h27 D w hw).ofUnit (-1)

/-- This is a nonidentity point, not the zero cusp. -/
theorem muMinus_ne_zero : muMinus h27 D w hw ≠ 0 := by
  intro h
  obtain ⟨n,hn⟩ := ((localTate h27 D w hw).ofUnit_eq_zero_iff (-1)).mp h
  have hnNorm := congrArg (fun x : (K h27 D w)ˣ => ‖(x : K h27 D w)‖) hn
  simp only [Units.coe_neg_one,norm_neg,norm_one,Units.val_zpow_eq_zpow_val,norm_zpow] at hnNorm
  have hpow := (zpow_right_injective₀ (localTate h27 D w hw).norm_q_pos
    (localTate h27 D w hw).norm_q_lt_one.ne) (hnNorm.symm.trans (zpow_zero _).symm)
  have hn0 : n = 0 := hpow
  rw [hn0,zpow_zero] at hn
  have hfield := congrArg (fun x : (K h27 D w)ˣ => (x : K h27 D w)) hn
  norm_num at hfield

/-- Its order divides two in the actual elliptic-curve group. -/
theorem two_muMinus : 2 • muMinus h27 D w hw = 0 := by
  rw [muMinus,(localTate h27 D w hw).nsmul_ofUnit]
  norm_num [(localTate h27 D w hw).ofUnit_one]

/-- The genuine original covering-point representative, for EVERY root choice and label. -/
def evaluationUnit (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ) : (K h27 D w)ˣ :=
  -(z.val ^ (2*j))
/-- Its ACTUAL elliptic point before the original graph-line quotient. -/
def evaluationPoint (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ) :
    (localCurve h27 D w).E.toAffine.Point :=
  (localTate h27 D w hw).ofUnit (evaluationUnit h27 D htwo w z j)

include hb in
/-- The original [ell] covering sends every such point to the SAME mu-minus point. -/
theorem evaluationPoint_over_muMinus
    (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ) :
    D.ℓ • evaluationPoint h27 D htwo w hw z j = muMinus h27 D w hw := by
  rw [evaluationPoint,(localTate h27 D w hw).nsmul_ofUnit,evaluationUnit,
    (ell_odd h27 D).neg_pow]
  have hp : (z.val ^ (2*j)) ^ D.ℓ = (localTate h27 D w hw).t.q ^ j := by
    rw [← pow_mul,show 2*j*D.ℓ = (2*D.ℓ)*j by ring,pow_mul,original_root_power h27 D htwo w hw hb]
  rw [hp,neg_eq_neg_one_mul,(localTate h27 D w hw).ofUnit_mul]
  have hq : (localTate h27 D w hw).ofUnit ((localTate h27 D w hw).t.q ^ j) = 0 := by
    apply (localTate h27 D w hw).ofUnit_eq_zero_of_mem
    exact Subgroup.pow_mem _ (Subgroup.mem_zpowers _) j
  rw [hq,add_zero]
  rfl

include hb in
/-- Noncuspidality is derived on the ACTUAL level-ell punctured curve. -/
theorem evaluationPoint_not_torsion
    (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ) :
    evaluationPoint h27 D htwo w hw z j ∉
      AddSubgroup.torsionBy (localCurve h27 D w).E.toAffine.Point D.ℓ := by
  intro h
  have hz := (AddSubgroup.torsionBy.nsmul_iff).mp h
  rw [evaluationPoint_over_muMinus h27 D htwo w hw hb] at hz
  exact muMinus_ne_zero h27 D w hw hz

include hb in
/-- Original root changes induce ONLY actual native graph-line translations. -/
theorem root_twist_graphLine
    (z z' : rootFiber D htwo (D.V.sectFin w)) (j : ℕ) :
    evaluationPoint h27 D htwo w hw z j - evaluationPoint h27 D htwo w hw z' j ∈
      (localTate h27 D w hw).graphLine D.ℓ := by
  let a := evaluationUnit h27 D htwo w z j / evaluationUnit h27 D htwo w z' j
  have hp : a ^ D.ℓ = 1 := by
    dsimp [a,evaluationUnit]
    rw [div_pow,(ell_odd h27 D).neg_pow,(ell_odd h27 D).neg_pow]
    have h1 : (z.val ^ (2*j)) ^ D.ℓ = (localTate h27 D w hw).t.q ^ j := by
      rw [← pow_mul,show 2*j*D.ℓ=(2*D.ℓ)*j by ring,pow_mul,original_root_power h27 D htwo w hw hb]
    have h2 : (z'.val ^ (2*j)) ^ D.ℓ = (localTate h27 D w hw).t.q ^ j := by
      rw [← pow_mul,show 2*j*D.ℓ=(2*D.ℓ)*j by ring,pow_mul,original_root_power h27 D htwo w hw hb]
    rw [h1,h2,div_self']
  refine ⟨a,hp,?_⟩
  rw [show a = evaluationUnit h27 D htwo w z j *
    (evaluationUnit h27 D htwo w z' j)⁻¹ by rfl,
    (localTate h27 D w hw).ofUnit_mul,(localTate h27 D w hw).ofUnit_inv]
  rfl

/-- Extract ACTUAL affine coordinates of the original nonzero two-torsion point. -/
theorem muMinus_some : ∃ (x y : K h27 D w)
    (h : (localCurve h27 D w).E.toAffine.Nonsingular x y),
    muMinus h27 D w hw = Affine.Point.some x y h := by
  cases he : muMinus h27 D w hw with
  | zero => exact False.elim (muMinus_ne_zero h27 D w hw he)
  | some x y h => exact ⟨x,y,h,rfl⟩

include hw in
/-- Original local level from the SAME bad-place theta datum. -/
theorem local_level : (localCurve h27 D w).level = D.ℓ :=
  (D.localData.bad_type w hw).2.1
/-- Original native subgroup, not a freely chosen graph-line quotient. -/
theorem local_M : (localCurve h27 D w).M = (localTate h27 D w hw).graphLine D.ℓ :=
  (D.localData.bad_type w hw).2.2.1

include hb in
/-- Actual covering points avoid the original punctures, with the original level. -/
theorem evaluationPoint_not_puncture
    (z : rootFiber D htwo (D.V.sectFin w)) (j : ℕ) :
    evaluationPoint h27 D htwo w hw z j ∉ (localCurve h27 D w).torsion := by
  rw [Orbicurve.torsion,local_level h27 D w hw]
  exact evaluationPoint_not_torsion h27 D htwo w hw hb z j

include hb in
/-- All original root choices define the SAME point modulo the actual native M. -/
theorem root_twist_nativeM
    (z z' : rootFiber D htwo (D.V.sectFin w)) (j : ℕ) :
    evaluationPoint h27 D htwo w hw z j - evaluationPoint h27 D htwo w hw z' j ∈
      (localCurve h27 D w).M := by
  rw [local_M h27 D w hw]
  exact root_twist_graphLine h27 D htwo w hw hb z z' j

end Iut.SourceFaithful.ActualOriginalThetaQEvaluationPoints
