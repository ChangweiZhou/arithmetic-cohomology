import RequestProject.Parshin.PrymAllRational.Arithmetic
import RequestProject.Parshin.PrymFixedModelRealization.CompactRationalNumberField
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PrymAllRational
open PrymFixedModelRealization PrymDoubleConic
open PrymFixedModelRealization.RationalNumberFieldSectionLift
variable {K : Type*} [Field K] [NumberField K]
variable {E V : Type*} [DecidableEq E] [AddCommGroup V] [PartialOrder V]
  [IsOrderedAddMonoid V] {M : FixedComparisonModel E V}
variable {u v : ℤ} {hN : boundaryHomogeneousIntegerValue u v ≠ 0}
variable (T : RationalNumberFieldSectionLift K M u v hN)
variable (G : T.GlobalBoundaryTraitCompatibility)

/-- The full finite stable-boundary mass, at all actual number-field
places, obeys the new lower bound. The comparison normalizes using the
proved sum of ramification times residue degrees, with no field-degree cap. -/
theorem number_field_boundary_coercivity : ∃ Clow : ℝ,
    2*fubiniStudyHeight (u:ℝ) (v:ℝ)-Clow ≤ G.fullBoundaryMass := by
  have hp : PrymDoubleConicPell.homogeneousBoundary u v ≠ 0 := by
    intro hp
    have hh : (boundaryHomogeneousIntegerValue u v : ℝ)=0 := by
      rw [boundaryHomogeneousIntegerValue_cast,boundary_integer_cast,hp,Int.cast_zero]
    exact hN (Int.cast_eq_zero.mp hh)
  obtain ⟨c,hc,hlow⟩ := frozen_boundary_lower_log
  exact ⟨M.errorConstant .boundary-Real.log c,
    arithmetic_coercivity (hlow u v hp) G.full_boundary_mass_comparison⟩
end ArithCoh.Parshin.PrymAllRational
