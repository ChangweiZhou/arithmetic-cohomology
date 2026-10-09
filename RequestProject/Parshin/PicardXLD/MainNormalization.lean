import RequestProject.Parshin.PicardXLC.DifferentialCoefficients

set_option autoImplicit false
namespace ArithCoh.Parshin.PicardXLD
variable {R : Type*} [CommRing R]

/-- Exact certificate on the main component, before any fraction-field step. -/
theorem main_normalization_syzygy (z u y H : R) :
    H^2*(z*u-y^2)=u*(z*H^2-u^3)-(y*H-u^2)*(y*H+u^2) := by ring

/-- Unit cancellation gives the actual coefficient relation y²=zu. -/
theorem main_square_relation (z u y : R) (H : Rˣ)
    (hu : u^3=z*(H:R)^2) (hy : y*(H:R)=u^2) : y^2=z*u := by
  apply (H^2).isUnit.mul_right_cancel
  change y^2*(H:R)^2=z*u*(H:R)^2
  linear_combination (y*(H:R)+u^2)*hy+u*hu

/-- Main differential coefficient identities in a field; dz is a common
formal factor. No dualizing sheaf or divisor order is asserted. -/
theorem main_fraction_coefficients {K : Type*} [Field K] (z u y H : K)
    (hH : H≠0) (hy0 : y≠0) (hu : u^3=z*H^2) (hy : y*H=u^2) :
    z/y^2=1/u ∧ 1/y=H/u^2 := by
  have hu0 : u≠0 := by
    intro h
    rw [h,zero_pow (by decide)] at hy
    exact mul_ne_zero hy0 hH hy
  have hsq : y^2=z*u := by
    have h : H^2*(z*u-y^2)=0 := by
      rw [main_normalization_syzygy,←hu,hy];ring
    have he := (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hH)
    exact (sub_eq_zero.mp he).symm
  constructor
  · field_simp [hy0,hu0]
    exact hsq.symm
  · field_simp [hy0,hu0]
    exact hy.symm

end ArithCoh.Parshin.PicardXLD
