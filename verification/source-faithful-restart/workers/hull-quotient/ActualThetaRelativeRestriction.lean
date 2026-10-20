import SourceThetaDataCarrier
import ActualThetaCoverEta

/-!
# Native relative evaluation is determined by the actual geometric restriction

EtTh Proposition 1.5(ii) places constant-field Kummer ambiguity in the
arithmetic H1 term. This file checks the needed elementary consequence on
THE SAME actual cover H, original arithmetic projection, and field mu_N:
two cover cocycles that agree on its genuine geometric kernel have the
same SIGNED ratio at any two arithmetic sections. No replacement group,
canonical eta existence, analytic function identification, or III3.12
comparison is assumed or concluded.
-/
noncomputable section
universe u
namespace Iut.SourceFaithful.ActualThetaRelativeRestriction
open NumberField Iut.Anabelian
open ActualHolomorphicPrimeStrip ActualThetaKummerSourceTypes ActualThetaCoverEta
variable (h27 : AffOrbicurve.CanLift27.{u})
include h27
variable (D : Iut.SourceFaithful.ThetaData h27)
variable (w : Index h27 D)
variable (A : ArithmeticProjection h27 D w) (C : GraphCharacter h27 D w)
variable (H : Subgroup (PiY h27 D w C))

/-- Literal arithmetic map on the SAME source doubled-cover subgroup. -/
def coverArithmetic : H →* GK h27 D w :=
  ((arithmetic h27 D w A).comp C.character.ker.subtype).comp H.subtype

/-- Actual ratio of source cocycles, retaining original field coefficients/action/topology. -/
def ratioCocycle (N : ℕ) (c d : CoverMuCocycle h27 D w A C H N) :
    CoverMuCocycle h27 D w A C H N where
  value g := c.value g / d.value g
  continuous_value := c.continuous_value.div' d.continuous_value
  cocycle g t := by
    change c.value (g*t) / d.value (g*t) = _
    rw [c.cocycle,d.cocycle,map_div]
    symm
    exact div_mul_div_comm _ _ _ _

/-- Equality is required only on the ACTUAL kernel of H -> GK. -/
def SameGeometricRestriction (N : ℕ) (c d : CoverMuCocycle h27 D w A C H N) : Prop :=
  ∀ g : CoverGeometric h27 D w A C H, c.value g.1 = d.value g.1

/-- Geometric agreement makes the true quotient cocycle trivial on that kernel. -/
theorem ratio_on_geometry (N : ℕ) (c d : CoverMuCocycle h27 D w A C H N)
    (hgeo : SameGeometricRestriction h27 D w A C H N c d)
    (g : CoverGeometric h27 D w A C H) :
    (ratioCocycle h27 D w A C H N c d).value g.1 = 1 := by
  change c.value g.1 / d.value g.1 = 1
  rw [hgeo g,div_self']

/-- A genuine arithmetic-fiber calculation, without assuming an inflation theorem. -/
theorem ratio_eq_of_arithmetic_eq (N : ℕ) (c d : CoverMuCocycle h27 D w A C H N)
    (hgeo : SameGeometricRestriction h27 D w A C H N c d)
    (g t : H)
    (hgt : coverArithmetic h27 D w A C H g = coverArithmetic h27 D w A C H t) :
    c.value g / d.value g = c.value t / d.value t := by
  let k : CoverGeometric h27 D w A C H := ⟨g⁻¹*t,by
    change coverArithmetic h27 D w A C H (g⁻¹*t) = 1
    rw [map_mul,map_inv,hgt,inv_mul_cancel]⟩
  let r := ratioCocycle h27 D w A C H N c d
  have hk : r.value k.1 = 1 := ratio_on_geometry h27 D w A C H N c d hgeo k
  have hr := r.cocycle g k.1
  rw [hk,map_one,one_mul] at hr
  have he : g*k.1 = t := by change g*(g⁻¹*t)=t; exact mul_inv_cancel_left _ _
  rw [he] at hr
  exact hr.symm

/-- The already SIGNED source section has identical j/0 ratios for both classes.
This removes only the common arithmetic ambiguity; it does not establish an
analytic theta class or assert that arbitrary H is the original doubled cover. -/
theorem signed_ratio_eq_of_arithmetic_eq
    (N : ℕ) (c d : CoverMuCocycle h27 D w A C H N)
    (hgeo : SameGeometricRestriction h27 D w A C H N c d)
    (g t : H)
    (hgt : coverArithmetic h27 D w A C H g = coverArithmetic h27 D w A C H t) :
    (c.value g)⁻¹ / (c.value t)⁻¹ = (d.value g)⁻¹ / (d.value t)⁻¹ := by
  have he := ratio_eq_of_arithmetic_eq h27 D w A C H N c d hgeo g t hgt
  simpa only [inv_div'] using congrArg (fun a : Mu h27 D w N => a⁻¹)
    ((div_eq_div_iff_div_eq_div).mp he)

/-- The true relative evaluation is independent of the common arithmetic ambiguity.
Sections are arbitrary only for this algebraic lemma; native consumers must bind
them to their genuine residue/path-derived decomposition before applying it. -/
theorem signed_ratio_at_sections
    (N : ℕ) (c d : CoverMuCocycle h27 D w A C H N)
    (hgeo : SameGeometricRestriction h27 D w A C H N c d)
    (s t : GK h27 D w →* H)
    (hs : (coverArithmetic h27 D w A C H).comp s = MonoidHom.id _)
    (ht : (coverArithmetic h27 D w A C H).comp t = MonoidHom.id _)
    (sigma : GK h27 D w) :
    (c.value (s sigma))⁻¹ / (c.value (t sigma))⁻¹ =
      (d.value (s sigma))⁻¹ / (d.value (t sigma))⁻¹ := by
  apply signed_ratio_eq_of_arithmetic_eq h27 D w A C H N c d hgeo
  exact (congrArg (fun f : GK h27 D w →* GK h27 D w => f sigma) hs).trans
    (congrArg (fun f : GK h27 D w →* GK h27 D w => f sigma) ht).symm

end Iut.SourceFaithful.ActualThetaRelativeRestriction

-- Exhaustive scoped named declaration audit.
#print axioms Iut.SourceFaithful.ActualThetaRelativeRestriction.coverArithmetic
#print axioms Iut.SourceFaithful.ActualThetaRelativeRestriction.ratioCocycle
#print axioms Iut.SourceFaithful.ActualThetaRelativeRestriction.SameGeometricRestriction
#print axioms Iut.SourceFaithful.ActualThetaRelativeRestriction.ratio_on_geometry
#print axioms Iut.SourceFaithful.ActualThetaRelativeRestriction.ratio_eq_of_arithmetic_eq
#print axioms Iut.SourceFaithful.ActualThetaRelativeRestriction.signed_ratio_eq_of_arithmetic_eq
#print axioms Iut.SourceFaithful.ActualThetaRelativeRestriction.signed_ratio_at_sections
