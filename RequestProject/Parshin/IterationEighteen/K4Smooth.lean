import RequestProject.Parshin.IterationEighteen.K4Quartic

set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ArithCoh.Parshin.IterationEighteen
variable {R : Type*} [CommRing R]

def smoothMultiplier0 (x y : R) : R := (36907584)*x^2*y^2+(-128568160)*x^2*y^1+(4711224)*x^2+(-377111316)*x^1*y^1+(4608728)*x^1+(3599908480)*y^4+(127858304)*y^3+(144856)*y^2+(42360)*y^1+(7211312608)

def smoothMultiplier1 (x y : R) : R := (-9226896)*x^3*y^2+(32142040)*x^3*y^1+(-1177806)*x^3+(94277829)*x^2*y^1+(-1152182)*x^2+(-899977120)*x^1*y^4+(-32294108)*x^1*y^3+(2259646)*x^1*y^2+(-94719)*x^1*y^1+(-1803150296)*x^1+(-329532)*y^4+(3932656)*y^3+(9020032)*y^2+(-717472)*y^1+(-296520)

def smoothMultiplier2 (x y : R) : R := (-9226896)*x^2*y^3+(9020032)*x^2+(-32142040)*x^1*y^3+(28887464)*x^1*y^2+(-3788630)*x^1*y^1+(-717472)*x^1+(-899977120)*y^5+(-31964576)*y^4+(-24445)*y^3+(-139273)*y^2+(-2703267868)*y^1+(-32261096)

/-- Integer Nullstellensatz certificate for the actual affine Jacobian ideal.
The generating rational computation is not trusted; ring verifies the identity. -/
theorem k4_affine_certificate (x y : R) :
    smoothMultiplier0 x y*k4Quartic x y 1+
    smoothMultiplier1 x y*k4Dx x y 1+
    smoothMultiplier2 x y*k4Dy x y 1=50479188256 := by
  unfold smoothMultiplier0 smoothMultiplier1 smoothMultiplier2 k4Quartic fourLines k4Dx k4Dy
  ring

theorem k4_affine_no_critical {K : Type*} [Field K] [CharZero K] (x y : K) :
    ¬(k4Quartic x y 1=0 ∧ k4Dx x y 1=0 ∧ k4Dy x y 1=0) := by
  rintro ⟨hf,hx,hy⟩
  have h := k4_affine_certificate x y
  rw [hf,hx,hy] at h
  norm_num at h

/-- Every nonzero characteristic-zero homogeneous point fails the actual
Jacobian test, using symmetry and the integer certificate in all charts. -/
theorem k4_projective_no_critical {K : Type*} [Field K] [CharZero K]
    {x y z : K} (hnz : x≠0 ∨ y≠0 ∨ z≠0) :
    ¬(k4Quartic x y z=0 ∧ k4Dx x y z=0 ∧ k4Dy x y z=0 ∧ k4Dz x y z=0) := by
  have main : ∀ x y z : K, z≠0 → k4Quartic x y z=0 →
      k4Dx x y z=0 → k4Dy x y z=0 → False := by
    intro x y z hz hf hx hy
    have hr := k4_scale z⁻¹ x y z
    simp only [inv_mul_cancel₀ hz,hf,hx,hy,mul_zero] at hr
    exact k4_affine_no_critical (z⁻¹*x) (z⁻¹*y) hr
  rintro ⟨hf,hx,hy,hz⟩
  rcases hnz with h | h | h
  · obtain ⟨ef,ex,ey⟩ := k4_swap_xz x y z
    exact main z y x h (ef.trans hf) (ex.trans hz) (ey.trans hy)
  · have ef : k4Quartic x z y=k4Quartic x y z := by unfold k4Quartic fourLines;ring
    have ex : k4Dx x z y=k4Dx x y z := by unfold k4Dx;ring
    have ey : k4Dy x z y=k4Dz x y z := by unfold k4Dy k4Dz;ring
    exact main x z y h (ef.trans hf) (ex.trans hx) (ey.trans hz)
  · exact main x y z h hf hx hy

end ArithCoh.Parshin.IterationEighteen
