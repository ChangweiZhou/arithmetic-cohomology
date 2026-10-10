import RequestProject.Parshin.PicardFittingBridge.SectionQuotient
import RequestProject.Parshin.PicardXLG.Normalization
set_option autoImplicit false
noncomputable section
namespace ArithCoh.Parshin.PicardFittingBridge
variable {R : Type*} [CommRing R]

/-- Determinantal ideals of the explicit cyclic presentations. These names
are intentionally not an assertion of general Fitting presentation invariance. -/
def cyclicPresentationIdeal (a : R) : Ideal R := Ideal.span {a}

theorem presentation_factorization (u : Rˣ) (s : R) :
    cyclicPresentationIdeal ((u:R)*s^3)=
      PicardXLH.presentationFitt0 s*cyclicPresentationIdeal s := by
  rw [cyclicPresentationIdeal,unit_section_ideal,PicardXLH.presentation_fitt_zero,
    cyclicPresentationIdeal,Ideal.span_singleton_mul_span_singleton]
  congr 1
  ring

/-- Explicit tame normalization is integral once the geometric discriminant
and frame relations are identified with the stated scalar data. -/
theorem tame_scalar {K : Type*} [Field K] (s d three : K)
    (hs : s≠0) (hthree : three≠0) :
    three⁻¹^18*(d*s^6)^2*(s⁻¹)^9=three⁻¹^18*d^2*s^3 := by
  field_simp <;> ring

def tameUnit (d three : Rˣ) : Rˣ := three⁻¹^18*d^2

theorem tame_unit_value (d three : Rˣ) :
    (tameUnit d three:R)=(↑(three⁻¹):R)^18*(d:R)^2 := by
  simp [tameUnit]

/-- Wild scalar cancellation reuses the actual XL-E transition determinant. -/
theorem wild_scalar {K : Type*} [Field K] (D l a : K)
    (h3 : (3:K)≠0) (hl : l^8=3) :
    PicardXLG.primitiveCoefficient D*(PicardXLE.frameMatrix l a).det^9=D^2 :=
  PicardXLG.wild_primitive_coefficient D l a h3 hl

/-- Basis changes by two actual invertible square matrices leave the
presentation determinant ideal unchanged. General presentation invariance
is a further theorem and is not silently inferred from this result. -/
theorem square_basis_invariance {n : Type*} [Fintype n] [DecidableEq n]
    (M P Q : Matrix n n R) (hP : IsUnit P.det) (hQ : IsUnit Q.det) :
    Ideal.span {(P*M*Q).det}=Ideal.span {M.det} := by
  rw [Matrix.det_mul,Matrix.det_mul,Ideal.span_singleton_mul_right_unit hQ,
    Ideal.span_singleton_mul_left_unit hP]
end ArithCoh.Parshin.PicardFittingBridge
