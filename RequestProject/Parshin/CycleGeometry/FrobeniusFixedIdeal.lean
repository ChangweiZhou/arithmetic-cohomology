import RequestProject.Parshin.SourceChannelSeventeen.FiniteShadow
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Ideal.Span
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ArithCoh.Parshin.CycleGeometry.Fixed

theorem finite_constants : ∀ c : ZMod 43, c^43=c := by decide +kernel

section Universal
variable {R : Type*} [CommRing R] [CharP R 43]

theorem fixed_point_factor (r c : R) (hc : c^43=c) :
    r^43-r=(r-c)*((r-c)^42-1) := by
  have h : (r-c)^43=r^43-c^43 := sub_pow_char r c
  rw [hc] at h
  linear_combination -h

variable {S : Type*} [CommRing S]
theorem unit_multipliers (a b u v : S) (hu : IsUnit u) (hv : IsUnit v) :
    Ideal.span ({a*u,b*v} : Set S)=Ideal.span ({a,b} : Set S) := by
  rw [Ideal.span_insert,Ideal.span_insert,
    Ideal.span_singleton_mul_right_unit hu,Ideal.span_singleton_mul_right_unit hv]

/-- Actual equality of localized Frobenius fixed-point and maximal-coordinate
ideals. The inverse factors are genuine units in the indicated localization;
no assumed intersection multiplicity appears in the statement. -/
theorem localized_fixed_ideal (r s c d : R) (hc : c^43=c) (hd : d^43=d) :
    let ur := (r-c)^42-1
    let us := (s-d)^42-1
    let L := Localization.Away (ur*us)
    Ideal.span ({algebraMap R L (r^43-r),algebraMap R L (s^43-s)} : Set L)=
      Ideal.span ({algebraMap R L (r-c),algebraMap R L (s-d)} : Set L) := by
  dsimp
  rw [fixed_point_factor r c hc,fixed_point_factor s d hd,map_mul,map_mul]
  apply unit_multipliers
  · exact IsLocalization.Away.isUnit_of_dvd (((r-c)^42-1)*((s-d)^42-1)) (dvd_mul_right _ _)
  · exact IsLocalization.Away.isUnit_of_dvd (((r-c)^42-1)*((s-d)^42-1)) (dvd_mul_left _ _)
end Universal
end ArithCoh.Parshin.CycleGeometry.Fixed
