module
public import RequestProject.Parshin.K4Pencil.Growth
set_option autoImplicit false
@[expose] public section
noncomputable section
open scoped BigOperators
namespace ArithCoh.Parshin.AllPrime
open ArithCoh.Parshin.K4Pencil
variable {R : Type*} [CommRing R]
def homogeneousD (u v : R) : R := (-461689330549653504)*u^0*v^21+(-81757485618167808)*u^3*v^18+(8816983743135744)*u^4*v^17+(-3343941277581312)*u^6*v^15+(436257008123904)*u^7*v^14+(221194305404928)*u^8*v^13+(-38681280774144)*u^9*v^12+(3393309376512)*u^10*v^11+(6722974384128)*u^11*v^10+(314914111488)*u^12*v^9+(-341090500608)*u^13*v^8+(-60618571776)*u^14*v^7+(388104192)*u^15*v^6+(1144192256)*u^16*v^5+(141769728)*u^17*v^4+(8045632)*u^18*v^3+(228984)*u^19*v^2+(3058)*u^20*v^1+(15)*u^21*v^0
def boundary (u v : R) := v^6*homogeneousD u v

theorem homogeneous_dehomogenization (u : R) : homogeneousD u 1 = D u := by
  unfold homogeneousD D
  ring

theorem homogeneous_scaling (k u v : R) :
    homogeneousD (k*u) (k*v) = k^21*homogeneousD u v := by
  unfold homogeneousD
  ring

theorem boundary_scaling (k u v : R) : boundary (k*u) (k*v) = k^27*boundary u v := by
  unfold boundary
  rw [homogeneous_scaling]
  ring

theorem infinity_coefficient : homogeneousD (1:R) 0 = 15 := by
  norm_num [homogeneousD]

theorem homogeneous_division {K : Type*} [Field K] (u v : K) (hv : v ≠ 0) :
    homogeneousD u v = v^21*D (u/v) := by
  unfold homogeneousD D
  field_simp
  <;> ring

theorem boundary_division {K : Type*} [Field K] (u v : K) (hv : v ≠ 0) :
    boundary u v = v^27*D (u/v) := by
  unfold boundary
  rw [homogeneous_division u v hv]
  ring

theorem boundary_int_cast (u v : ℤ) : ((boundary u v : ℤ):ℝ) = boundary (u:ℝ) (v:ℝ) := by
  simp [boundary,homogeneousD]

theorem tail_boundary_growth {u v : ℝ} (hv : 0 < v) (ht : 1024 ≤ u/v) :
    10*u^21*v^6 ≤ boundary u v := by
  rw [boundary_division u v (ne_of_gt hv)]
  have h := mul_le_mul_of_nonneg_left (D_growth ht) (pow_nonneg hv.le 27)
  have he : v^27*(10*(u/v)^21) = 10*u^21*v^6 := by field_simp <;> ring
  rw [he] at h
  exact h

theorem tail_boundary_positive {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : 1024 ≤ u/v) : 0 < boundary u v :=
  (by positivity : 0 < 10*u^21*v^6).trans_le (tail_boundary_growth hv ht)

theorem tail_boundary_log {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (ht : 1024 ≤ u/v) :
    21*Real.log u+6*Real.log v+Real.log 10 ≤ Real.log (boundary u v) := by
  have h := Real.log_le_log (by positivity : 0 < 10*u^21*v^6) (tail_boundary_growth hv ht)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),
    Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith

/-- Scalar equation changes are proved before any integral lattice inputs. -/
theorem reciprocal_equation {K : Type*} [Field K] (u v x y z : K) (hu : u ≠ 0) :
    v*perturbation x y z+u*infinityForm x y z =
      u*(infinityForm x y z+(v/u)*perturbation x y z) := by field_simp <;> ring

theorem bounded_equation {K : Type*} [Field K] (u v x y z : K) (hv : v ≠ 0) :
    v*perturbation x y z+u*infinityForm x y z = v*pencil (u/v) x y z := by
  unfold pencil
  field_simp
  <;> ring
end ArithCoh.Parshin.AllPrime
