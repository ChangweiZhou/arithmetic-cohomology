import RequestProject.Parshin.UnitCentre.Infinity
import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Analysis.Complex.Polynomial.Basic

set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.CompactPlucker
variable {R : Type*} [CommRing R]

def limitCubic (r b : R) : Cubic R :=
  ⟨2*r-4,6*r-5-2*r*b^2,4*r-2*b^2,1+2*b^4⟩

lemma limiting_chart {K : Type*} [Field K] [CharZero K] (r b z : K) (hr : r^2-r+1=0) :
    UnitCentre.limitFamily (1+r*z) b z=
      (limitCubic r b).a*z^3+(limitCubic r b).b*z^2+
        (limitCubic r b).c*z+(limitCubic r b).d := by
  have h := UnitCentre.root_powers r hr
  unfold UnitCentre.limitFamily limitCubic
  dsimp
  ring_nf
  simp only [h.1,h.2.1,h.2.2.1]
  ring

lemma cubic_zero_discriminant (r : R) (hr : r^2-r+1=0) :
    (limitCubic r 0).discr=12*r := by
  unfold limitCubic Cubic.discr
  dsimp
  linear_combination (64*r^2+128*r+68)*hr

lemma cubic_one_discriminant (r : R) (hr : r^2-r+1=0) :
    (limitCubic r 1).discr=36*(71*r-29) := by
  unfold limitCubic Cubic.discr
  dsimp
  linear_combination (-256*r^2+1600*r-3532)*hr

lemma cubic_rho_coefficients (r : R) (hr : r^2-r+1=0) :
    limitCubic r r=⟨2*r-4,6*r-3,2*r+2,1-2*r⟩ := by
  have hp := UnitCentre.root_powers r hr
  apply Cubic.ext
  · rfl
  · change 6*r-5-2*r*r^2=6*r-3
    linear_combination -2*(r+1)*hr
  · change 4*r-2*r^2=2*r+2
    linear_combination -2*hr
  · change 1+2*r^4=1-2*r
    rw [hp.2.2.1]
    ring

lemma cubic_rho_discriminant (r : R) (hr : r^2-r+1=0) :
    (limitCubic r r).discr=-720*r := by
  rw [cubic_rho_coefficients r hr]
  unfold Cubic.discr
  dsimp
  linear_combination (512*r^2+1024*r+272)*hr

/-- Exact nonzero certificates, with characteristic zero essential for the constants. -/
theorem limiting_discriminants_nonzero {K : Type*} [Field K] [CharZero K]
    (r : K) (hr : r^2-r+1=0) :
    (limitCubic r 0).discr ≠ 0 ∧ (limitCubic r 1).discr ≠ 0 ∧
      (limitCubic r r).discr ≠ 0 := by
  have hr0 := (UnitCentre.rootUnit r hr).isUnit.ne_zero
  have hn : 71*r-29 ≠ 0 := by
    intro h
    have he : r=29/71 := by linear_combination h/71
    rw [he] at hr
    norm_num at hr
  rw [cubic_zero_discriminant r hr,cubic_one_discriminant r hr,cubic_rho_discriminant r hr]
  exact ⟨mul_ne_zero (by norm_num) hr0,mul_ne_zero (by norm_num) hn,
    mul_ne_zero (by norm_num) hr0⟩

/-- Distinctness of any three listed roots is derived from the discriminant;
root continuation and a complete root listing are separate geometric/analytic tasks. -/
theorem roots_distinct {K : Type*} [Field K] [CharZero K]
    (r b x y z : K) (hr : r^2-r+1=0)
    (hdisc : (limitCubic r b).discr ≠ 0)
    (hroots : (Cubic.map (RingHom.id K) (limitCubic r b)).roots={x,y,z}) :
    x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have ha : (limitCubic r b).a ≠ 0 := by
    change 2*r-4 ≠ 0
    rw [show 2*r-4=2*(r-2) by ring]
    exact (UnitCentre.centre_partial r hr).2
  exact (Cubic.discr_ne_zero_iff_roots_ne ha hroots).mp hdisc
/-- Algebraic closure supplies a complete distinct root list for each limiting
complex cubic. This is independent of parameter-dependent root continuation. -/
theorem complex_distinct_roots (r b : ℂ) (hr : r^2-r+1=0)
    (hdisc : (limitCubic r b).discr ≠ 0) :
    ∃ x y z : ℂ, (Cubic.map (RingHom.id ℂ) (limitCubic r b)).roots={x,y,z} ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have ha : (limitCubic r b).a ≠ 0 := by
    change 2*r-4 ≠ 0
    rw [show 2*r-4=2*(r-2) by ring]
    exact (UnitCentre.centre_partial r hr).2
  have hs : ((limitCubic r b).toPoly.map (RingHom.id ℂ)).Splits := IsAlgClosed.splits _
  obtain ⟨x,y,z,hroots⟩ := (Cubic.splits_iff_roots_eq_three ha).mp hs
  exact ⟨x,y,z,hroots,roots_distinct r b x y z hr hdisc hroots⟩
end ArithCoh.Parshin.CompactPlucker
